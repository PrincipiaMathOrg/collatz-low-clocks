/- R329 forest cover group 22 (z % 32 = 22):
   570 leaves in 12 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group22Part1
import Collatz.Community.Ledger.R329Group22Part2
import Collatz.Community.Ledger.R329Group22Part3
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup22 : List (Nat × Nat × List Int) :=
  leavesGlobal22_01 ++
  leavesGlobal22_02 ++
  leavesGlobal22_03 ++
  leavesGlobal22_04 ++
  leavesGlobal22_05 ++
  leavesGlobal22_06 ++
  leavesGlobal22_07 ++
  leavesGlobal22_08 ++
  leavesGlobal22_09 ++
  leavesGlobal22_10 ++
  leavesGlobal22_11 ++
  leavesGlobal22_12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie22 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 22 65536) (.node (.leaf 32790 131072) (.leaf 98326 131072))) (.leaf 16406 32768)) (.node (.node (.leaf 8214 65536) (.node (.node (.leaf 40982 262144) (.leaf 172054 262144)) (.leaf 106518 131072))) (.leaf 24598 32768))) (.node (.node (.node (.node (.node (.leaf 4118 262144) (.leaf 135190 262144)) (.node (.leaf 69654 262144) (.leaf 200726 262144))) (.node (.node (.leaf 36886 262144) (.leaf 167958 262144)) (.leaf 102422 131072))) (.node (.node (.node (.leaf 20502 262144) (.node (.leaf 151574 524288) (.leaf 413718 524288))) (.leaf 86038 131072)) (.node (.leaf 53270 131072) (.leaf 118806 131072)))) (.node (.leaf 12310 32768) (.node (.leaf 28694 65536) (.leaf 61462 65536))))) (.leaf 2070 4096)) (.node (.node (.leaf 1046 8192) (.node (.node (.leaf 5142 32768) (.leaf 21526 32768)) (.leaf 13334 16384))) (.node (.leaf 3094 8192) (.node (.leaf 7190 16384) (.leaf 15382 16384))))) (.node (.node (.node (.node (.node (.leaf 534 32768) (.leaf 16918 32768)) (.node (.node (.node (.leaf 8726 131072) (.node (.leaf 74262 262144) (.leaf 205334 262144))) (.node (.leaf 41494 131072) (.leaf 107030 131072))) (.node (.leaf 25110 65536) (.leaf 57878 65536)))) (.leaf 4630 8192)) (.node (.node (.leaf 2582 16384) (.leaf 10774 16384)) (.node (.node (.node (.node (.node (.leaf 6678 262144) (.node (.leaf 137750 524288) (.node (.leaf 399894 1048576) (.leaf 924182 1048576)))) (.leaf 72214 131072)) (.leaf 39446 65536)) (.node (.leaf 23062 65536) (.leaf 55830 65536))) (.node (.leaf 14870 32768) (.node (.leaf 31254 65536) (.node (.node (.leaf 64022 262144) (.leaf 195094 262144)) (.node (.node (.leaf 129558 524288) (.leaf 391702 524288)) (.leaf 260630 262144)))))))) (.node (.node (.leaf 1558 8192) (.leaf 5654 8192)) (.node (.leaf 3606 8192) (.node (.node (.leaf 7702 32768) (.leaf 24086 32768)) (.leaf 15894 16384)))))) (.node (.node (.node (.leaf 278 4096) (.node (.node (.node (.leaf 2326 32768) (.leaf 18710 32768)) (.leaf 10518 16384)) (.leaf 6422 8192))) (.node (.node (.node (.leaf 1302 16384) (.leaf 9494 16384)) (.node (.leaf 5398 16384) (.node (.leaf 13590 32768) (.leaf 29974 32768)))) (.node (.leaf 3350 8192) (.leaf 7446 8192)))) (.node (.node (.node (.leaf 790 8192) (.node (.leaf 4886 16384) (.node (.leaf 13078 32768) (.node (.leaf 29462 65536) (.leaf 62230 65536))))) (.node (.leaf 2838 8192) (.node (.leaf 6934 16384) (.node (.node (.node (.node (.node (.leaf 15126 524288) (.leaf 277270 524288)) (.leaf 146198 262144)) (.leaf 80662 131072)) (.node (.leaf 47894 131072) (.node (.leaf 113430 262144) (.leaf 244502 262144)))) (.leaf 31510 32768))))) (.node (.leaf 1814 4096) (.leaf 3862 4096))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 150 32768) (.leaf 16534 32768)) (.node (.leaf 8342 32768) (.leaf 24726 32768))) (.node (.node (.node (.leaf 4246 65536) (.node (.leaf 37014 131072) (.leaf 102550 131072))) (.leaf 20630 32768)) (.node (.leaf 12438 32768) (.node (.node (.leaf 28822 131072) (.node (.leaf 94358 262144) (.node (.leaf 225430 524288) (.leaf 487574 524288)))) (.node (.leaf 61590 131072) (.leaf 127126 131072)))))) (.node (.leaf 2198 8192) (.node (.leaf 6294 16384) (.leaf 14486 16384)))) (.node (.node (.leaf 1174 8192) (.node (.node (.leaf 5270 32768) (.node (.leaf 21654 65536) (.leaf 54422 65536))) (.leaf 13462 16384))) (.node (.node (.leaf 3222 16384) (.leaf 11414 16384)) (.node (.leaf 7318 16384) (.node (.leaf 15510 32768) (.leaf 31894 32768)))))) (.node (.node (.node (.node (.leaf 662 16384) (.node (.leaf 8854 32768) (.leaf 25238 32768))) (.node (.node (.leaf 4758 32768) (.leaf 21142 32768)) (.leaf 12950 16384))) (.node (.node (.node (.leaf 2710 32768) (.leaf 19094 32768)) (.node (.leaf 10902 32768) (.node (.leaf 27286 65536) (.leaf 60054 65536)))) (.node (.node (.node (.node (.leaf 6806 131072) (.leaf 72342 131072)) (.leaf 39574 65536)) (.leaf 23190 32768)) (.leaf 14998 16384)))) (.node (.node (.leaf 1686 8192) (.node (.leaf 5782 16384) (.node (.leaf 13974 32768) (.leaf 30358 32768)))) (.leaf 3734 4096)))) (.node (.node (.node (.node (.node (.leaf 406 16384) (.leaf 8598 16384)) (.node (.leaf 4502 16384) (.leaf 12694 16384))) (.node (.leaf 2454 8192) (.node (.node (.leaf 6550 32768) (.node (.node (.leaf 22934 131072) (.node (.leaf 88470 262144) (.node (.leaf 219542 524288) (.leaf 481686 524288)))) (.leaf 55702 65536))) (.leaf 14742 16384)))) (.node (.node (.node (.leaf 1430 16384) (.node (.node (.leaf 9622 65536) (.leaf 42390 65536)) (.node (.node (.node (.leaf 26006 262144) (.leaf 157078 262144)) (.leaf 91542 131072)) (.leaf 58774 65536)))) (.leaf 5526 8192)) (.node (.node (.leaf 3478 16384) (.node (.leaf 11670 32768) (.node (.leaf 28054 65536) (.leaf 60822 65536)))) (.node (.node (.leaf 7574 32768) (.node (.leaf 23958 65536) (.leaf 56726 65536))) (.leaf 15766 16384))))) (.node (.node (.leaf 918 4096) (.leaf 2966 4096)) (.leaf 1942 2048))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 86 16384) (.node (.node (.leaf 8278 65536) (.leaf 41046 65536)) (.leaf 24662 32768))) (.leaf 4182 8192)) (.leaf 2134 4096)) (.node (.leaf 1110 4096) (.leaf 3158 4096))) (.node (.node (.leaf 598 4096) (.node (.node (.node (.leaf 2646 32768) (.node (.node (.node (.leaf 19030 262144) (.leaf 150102 262144)) (.leaf 84566 131072)) (.node (.leaf 51798 131072) (.leaf 117334 131072)))) (.leaf 10838 16384)) (.leaf 6742 8192))) (.node (.node (.leaf 1622 8192) (.node (.leaf 5718 16384) (.node (.leaf 13910 32768) (.leaf 30294 32768)))) (.leaf 3670 4096)))) (.node (.node (.node (.node (.node (.leaf 342 16384) (.node (.node (.node (.leaf 8534 131072) (.leaf 74070 131072)) (.leaf 41302 65536)) (.node (.leaf 24918 65536) (.leaf 57686 65536)))) (.node (.node (.leaf 4438 32768) (.leaf 20822 32768)) (.node (.leaf 12630 32768) (.node (.leaf 29014 65536) (.leaf 61782 65536))))) (.node (.node (.node (.leaf 2390 32768) (.node (.node (.node (.leaf 18774 262144) (.leaf 149846 262144)) (.node (.node (.leaf 84310 524288) (.leaf 346454 524288)) (.node (.leaf 215382 524288) (.leaf 477526 524288)))) (.node (.leaf 51542 131072) (.leaf 117078 131072)))) (.leaf 10582 16384)) (.leaf 6486 8192))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1366 262144) (.leaf 132438 262144)) (.leaf 66902 131072)) (.leaf 34134 65536)) (.leaf 17750 32768)) (.node (.leaf 9558 32768) (.leaf 25942 32768))) (.node (.node (.node (.leaf 5462 65536) (.leaf 38230 65536)) (.node (.leaf 21846 65536) (.node (.leaf 54614 131072) (.leaf 120150 131072)))) (.node (.leaf 13654 32768) (.leaf 30038 32768)))) (.node (.node (.node (.leaf 3414 32768) (.leaf 19798 32768)) (.leaf 11606 16384)) (.node (.node (.node (.node (.node (.node (.leaf 7510 524288) (.leaf 269654 524288)) (.node (.leaf 138582 524288) (.node (.leaf 400726 1048576) (.leaf 925014 1048576)))) (.node (.leaf 73046 262144) (.leaf 204118 262144))) (.leaf 40278 65536)) (.node (.node (.node (.node (.leaf 23894 524288) (.leaf 286038 524288)) (.leaf 154966 262144)) (.leaf 89430 131072)) (.leaf 56662 65536))) (.leaf 15702 16384))))) (.node (.node (.node (.node (.node (.leaf 854 32768) (.leaf 17238 32768)) (.leaf 9046 16384)) (.node (.node (.node (.node (.leaf 4950 131072) (.leaf 70486 131072)) (.node (.node (.node (.node (.node (.node (.leaf 37718 4194304) (.leaf 2134870 4194304)) (.leaf 1086294 2097152)) (.node (.leaf 562006 2097152) (.leaf 1610582 2097152))) (.leaf 299862 524288)) (.node (.node (.leaf 168790 1048576) (.leaf 693078 1048576)) (.leaf 430934 524288))) (.leaf 103254 131072))) (.node (.leaf 21334 65536) (.node (.node (.node (.leaf 54102 524288) (.node (.leaf 316246 1048576) (.leaf 840534 1048576))) (.leaf 185174 262144)) (.node (.node (.node (.leaf 119638 1048576) (.node (.node (.leaf 643926 4194304) (.node (.leaf 2741078 8388608) (.leaf 6935382 8388608))) (.leaf 1692502 2097152))) (.node (.leaf 381782 1048576) (.node (.node (.leaf 906070 4194304) (.leaf 3003222 4194304)) (.leaf 1954646 2097152)))) (.node (.node (.leaf 250710 1048576) (.leaf 774998 1048576)) (.leaf 512854 524288)))))) (.leaf 13142 16384))) (.node (.node (.leaf 2902 16384) (.node (.node (.leaf 11094 65536) (.node (.leaf 43862 131072) (.leaf 109398 131072))) (.leaf 27478 32768))) (.node (.leaf 6998 16384) (.node (.leaf 15190 32768) (.node (.leaf 31574 65536) (.leaf 64342 65536)))))) (.node (.node (.node (.node (.node (.leaf 1878 65536) (.leaf 34646 65536)) (.node (.node (.leaf 18262 131072) (.node (.leaf 83798 262144) (.leaf 214870 262144))) (.node (.leaf 51030 131072) (.leaf 116566 131072)))) (.leaf 10070 16384)) (.node (.leaf 5974 16384) (.node (.leaf 14166 32768) (.leaf 30550 32768)))) (.node (.node (.node (.node (.leaf 3926 65536) (.leaf 36694 65536)) (.node (.node (.node (.leaf 20310 262144) (.leaf 151382 262144)) (.leaf 85846 131072)) (.node (.leaf 53078 131072) (.leaf 118614 131072)))) (.node (.node (.leaf 12118 65536) (.node (.leaf 44886 131072) (.leaf 110422 131072))) (.node (.node (.node (.node (.leaf 28502 524288) (.leaf 290646 524288)) (.leaf 159574 262144)) (.leaf 94038 131072)) (.node (.node (.leaf 61270 262144) (.node (.node (.leaf 192342 1048576) (.node (.leaf 716630 2097152) (.leaf 1765206 2097152))) (.node (.leaf 454486 1048576) (.node (.leaf 978774 2097152) (.node (.leaf 2027350 4194304) (.leaf 4124502 4194304)))))) (.node (.leaf 126806 262144) (.node (.leaf 257878 524288) (.node (.node (.node (.leaf 520022 4194304) (.leaf 2617174 4194304)) (.leaf 1568598 2097152)) (.leaf 1044310 1048576)))))))) (.node (.node (.node (.leaf 8022 65536) (.node (.node (.node (.node (.node (.leaf 40790 2097152) (.leaf 1089366 2097152)) (.leaf 565078 1048576)) (.node (.node (.leaf 302934 2097152) (.node (.leaf 1351510 4194304) (.leaf 3448662 4194304))) (.node (.leaf 827222 2097152) (.node (.leaf 1875798 4194304) (.node (.leaf 3972950 8388608) (.leaf 8167254 8388608)))))) (.leaf 171862 262144)) (.leaf 106326 131072))) (.node (.leaf 24406 65536) (.node (.node (.leaf 57174 262144) (.node (.leaf 188246 524288) (.leaf 450390 524288))) (.node (.leaf 122710 262144) (.leaf 253782 262144))))) (.node (.node (.leaf 16214 65536) (.leaf 48982 65536)) (.node (.leaf 32598 65536) (.leaf 65366 65536))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 214 262144) (.node (.node (.node (.leaf 131286 2097152) (.leaf 1179862 2097152)) (.leaf 655574 1048576)) (.node (.leaf 393430 1048576) (.leaf 917718 1048576)))) (.node (.leaf 65750 262144) (.node (.leaf 196822 524288) (.leaf 458966 524288)))) (.node (.node (.node (.leaf 32982 524288) (.leaf 295126 524288)) (.leaf 164054 262144)) (.node (.node (.leaf 98518 524288) (.leaf 360662 524288)) (.leaf 229590 262144)))) (.node (.node (.leaf 16598 131072) (.node (.leaf 82134 262144) (.leaf 213206 262144))) (.node (.leaf 49366 131072) (.leaf 114902 131072)))) (.leaf 8406 16384)) (.leaf 4310 8192)) (.node (.node (.node (.node (.node (.node (.leaf 2262 262144) (.node (.leaf 133334 524288) (.node (.leaf 395478 1048576) (.leaf 919766 1048576)))) (.node (.node (.node (.node (.leaf 67798 2097152) (.leaf 1116374 2097152)) (.node (.node (.node (.leaf 592086 8388608) (.node (.leaf 4786390 16777216) (.leaf 13174998 16777216))) (.leaf 2689238 4194304)) (.node (.node (.leaf 1640662 8388608) (.leaf 5834966 8388608)) (.leaf 3737814 4194304)))) (.leaf 329942 524288)) (.node (.leaf 198870 524288) (.leaf 461014 524288)))) (.leaf 35030 65536)) (.node (.leaf 18646 65536) (.leaf 51414 65536))) (.node (.node (.leaf 10454 65536) (.node (.node (.node (.leaf 43222 524288) (.leaf 305366 524288)) (.node (.leaf 174294 524288) (.leaf 436438 524288))) (.leaf 108758 131072))) (.node (.node (.node (.leaf 26838 262144) (.leaf 157910 262144)) (.leaf 92374 131072)) (.node (.leaf 59606 131072) (.leaf 125142 131072))))) (.node (.node (.node (.leaf 6358 65536) (.node (.leaf 39126 131072) (.node (.leaf 104662 262144) (.leaf 235734 262144)))) (.node (.node (.leaf 22742 131072) (.node (.leaf 88278 262144) (.leaf 219350 262144))) (.leaf 55510 65536))) (.node (.node (.node (.leaf 14550 131072) (.leaf 80086 131072)) (.leaf 47318 65536)) (.leaf 30934 32768))))) (.node (.node (.leaf 1238 8192) (.leaf 5334 8192)) (.node (.node (.node (.leaf 3286 32768) (.node (.leaf 19670 65536) (.node (.leaf 52438 131072) (.leaf 117974 131072)))) (.leaf 11478 16384)) (.node (.leaf 7382 16384) (.node (.leaf 15574 32768) (.node (.leaf 31958 65536) (.node (.leaf 64726 131072) (.node (.node (.node (.leaf 130262 1048576) (.node (.node (.leaf 654550 4194304) (.leaf 2751702 4194304)) (.leaf 1703126 2097152))) (.leaf 392406 524288)) (.leaf 261334 262144))))))))) (.node (.node (.node (.node (.node (.leaf 726 32768) (.leaf 17110 32768)) (.node (.leaf 8918 32768) (.leaf 25302 32768))) (.node (.leaf 4822 16384) (.leaf 13014 16384))) (.leaf 2774 4096)) (.node (.leaf 1750 4096) (.node (.leaf 3798 8192) (.leaf 7894 8192))))) (.node (.node (.node (.node (.leaf 470 8192) (.leaf 4566 8192)) (.node (.node (.leaf 2518 16384) (.leaf 10710 16384)) (.leaf 6614 8192))) (.leaf 1494 2048)) (.node (.node (.leaf 982 4096) (.node (.node (.leaf 3030 16384) (.node (.node (.leaf 11222 65536) (.leaf 43990 65536)) (.leaf 27606 32768))) (.leaf 7126 8192))) (.node (.node (.leaf 2006 8192) (.node (.node (.leaf 6102 32768) (.leaf 22486 32768)) (.node (.leaf 14294 32768) (.leaf 30678 32768)))) (.leaf 4054 4096))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 54 32768) (.node (.leaf 16438 65536) (.node (.node (.leaf 49206 262144) (.leaf 180278 262144)) (.leaf 114742 131072)))) (.node (.leaf 8246 32768) (.node (.leaf 24630 65536) (.leaf 57398 65536)))) (.leaf 4150 8192)) (.leaf 2102 4096)) (.leaf 1078 2048)) (.node (.node (.node (.leaf 566 8192) (.leaf 4662 8192)) (.leaf 2614 4096)) (.node (.leaf 1590 4096) (.node (.leaf 3638 8192) (.node (.leaf 7734 16384) (.node (.leaf 15926 32768) (.leaf 32310 32768))))))) (.node (.node (.node (.leaf 310 4096) (.node (.leaf 2358 8192) (.leaf 6454 8192))) (.node (.leaf 1334 4096) (.leaf 3382 4096))) (.node (.node (.leaf 822 4096) (.node (.node (.node (.node (.leaf 2870 65536) (.node (.leaf 35638 131072) (.leaf 101174 131072))) (.leaf 19254 32768)) (.node (.node (.node (.node (.leaf 11062 262144) (.node (.node (.leaf 142134 1048576) (.node (.leaf 666422 2097152) (.node (.leaf 1714998 4194304) (.leaf 3812150 4194304)))) (.node (.leaf 404278 1048576) (.node (.leaf 928566 2097152) (.leaf 1977142 2097152))))) (.node (.node (.leaf 76598 524288) (.leaf 338742 524288)) (.node (.leaf 207670 524288) (.node (.leaf 469814 1048576) (.node (.leaf 994102 2097152) (.leaf 2042678 2097152)))))) (.leaf 43830 65536)) (.node (.node (.leaf 27446 131072) (.leaf 92982 131072)) (.node (.leaf 60214 131072) (.leaf 125750 131072))))) (.node (.leaf 6966 16384) (.leaf 15158 16384)))) (.leaf 1846 2048)))) (.node (.node (.node (.leaf 182 2048) (.leaf 1206 2048)) (.node (.node (.leaf 694 4096) (.node (.leaf 2742 8192) (.leaf 6838 8192))) (.node (.leaf 1718 4096) (.leaf 3766 4096)))) (.node (.node (.leaf 438 2048) (.node (.leaf 1462 4096) (.node (.leaf 3510 8192) (.leaf 7606 8192)))) (.node (.node (.node (.node (.leaf 950 16384) (.leaf 9142 16384)) (.node (.node (.leaf 5046 32768) (.leaf 21430 32768)) (.leaf 13238 16384))) (.leaf 2998 4096)) (.node (.leaf 1974 4096) (.leaf 4022 4096)))))) (.node (.node (.node (.leaf 118 1024) (.leaf 630 1024)) (.node (.node (.node (.leaf 374 4096) (.node (.node (.leaf 2422 16384) (.node (.leaf 10614 32768) (.node (.node (.leaf 26998 131072) (.node (.node (.leaf 92534 524288) (.leaf 354678 524288)) (.leaf 223606 262144))) (.node (.leaf 59766 131072) (.leaf 125302 131072))))) (.node (.node (.node (.node (.leaf 6518 131072) (.node (.leaf 72054 262144) (.leaf 203126 262144))) (.leaf 39286 65536)) (.node (.leaf 22902 65536) (.leaf 55670 65536))) (.leaf 14710 16384)))) (.node (.node (.node (.leaf 1398 16384) (.leaf 9590 16384)) (.leaf 5494 8192)) (.node (.node (.leaf 3446 16384) (.leaf 11638 16384)) (.leaf 7542 8192)))) (.node (.node (.node (.node (.node (.leaf 886 32768) (.leaf 17270 32768)) (.node (.leaf 9078 32768) (.leaf 25462 32768))) (.node (.leaf 4982 16384) (.leaf 13174 16384))) (.node (.node (.leaf 2934 16384) (.leaf 11126 16384)) (.node (.leaf 7030 16384) (.leaf 15222 16384)))) (.leaf 1910 2048)))) (.node (.leaf 246 512) (.leaf 502 512)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check22 : coverTrie22.check 22 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie22_cylinders :
    coverTrie22.cylinders =
      leavesGroup22.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup22_shape :
    (leavesGroup22.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup22, leavesGlobal22_01, leavesGlobal22_02, leavesGlobal22_03, leavesGlobal22_04, leavesGlobal22_05, leavesGlobal22_06, leavesGlobal22_07, leavesGlobal22_08, leavesGlobal22_09, leavesGlobal22_10, leavesGlobal22_11, leavesGlobal22_12, List.all_append,
    leavesGlobal_shape_of leavesChunk22_01_shape.2 table22_01_shape,
    leavesGlobal_shape_of leavesChunk22_02_shape.2 table22_02_shape,
    leavesGlobal_shape_of leavesChunk22_03_shape.2 table22_03_shape,
    leavesGlobal_shape_of leavesChunk22_04_shape.2 table22_04_shape,
    leavesGlobal_shape_of leavesChunk22_05_shape.2 table22_05_shape,
    leavesGlobal_shape_of leavesChunk22_06_shape.2 table22_06_shape,
    leavesGlobal_shape_of leavesChunk22_07_shape.2 table22_07_shape,
    leavesGlobal_shape_of leavesChunk22_08_shape.2 table22_08_shape,
    leavesGlobal_shape_of leavesChunk22_09_shape.2 table22_09_shape,
    leavesGlobal_shape_of leavesChunk22_10_shape.2 table22_10_shape,
    leavesGlobal_shape_of leavesChunk22_11_shape.2 table22_11_shape,
    leavesGlobal_shape_of leavesChunk22_12_shape.2 table22_12_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global22 :
    (leavesGroup22.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup22, List.all_append,
    leavesGlobal22_01_all endsAt endsAt_natAbs table22_01_endsAt,
    leavesGlobal22_02_all endsAt endsAt_natAbs table22_02_endsAt,
    leavesGlobal22_03_all endsAt endsAt_natAbs table22_03_endsAt,
    leavesGlobal22_04_all endsAt endsAt_natAbs table22_04_endsAt,
    leavesGlobal22_05_all endsAt endsAt_natAbs table22_05_endsAt,
    leavesGlobal22_06_all endsAt endsAt_natAbs table22_06_endsAt,
    leavesGlobal22_07_all endsAt endsAt_natAbs table22_07_endsAt,
    leavesGlobal22_08_all endsAt endsAt_natAbs table22_08_endsAt,
    leavesGlobal22_09_all endsAt endsAt_natAbs table22_09_endsAt,
    leavesGlobal22_10_all endsAt endsAt_natAbs table22_10_endsAt,
    leavesGlobal22_11_all endsAt endsAt_natAbs table22_11_endsAt,
    leavesGlobal22_12_all endsAt endsAt_natAbs table22_12_endsAt, Bool.and_self]

theorem path_all_group22 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 22) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie22) (r := 22)
      (d := 5) (z := z) trie_check22 hz
  rw [coverTrie22_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup22_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global22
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

#print axioms trie_check22
#print axioms coverTrie22_cylinders
#print axioms leavesGroup22_shape
#print axioms all_leaves_global22
#print axioms path_all_group22

end R329Forest
