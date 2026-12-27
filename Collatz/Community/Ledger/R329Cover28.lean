/- R329 forest cover group 28 (z % 32 = 28):
   616 leaves in 13 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group28Part1
import Collatz.Community.Ledger.R329Group28Part2
import Collatz.Community.Ledger.R329Group28Part3
import Collatz.Community.Ledger.R329Group28Part4
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup28 : List (Nat × Nat × List Int) :=
  leavesGlobal28_01 ++
  leavesGlobal28_02 ++
  leavesGlobal28_03 ++
  leavesGlobal28_04 ++
  leavesGlobal28_05 ++
  leavesGlobal28_06 ++
  leavesGlobal28_07 ++
  leavesGlobal28_08 ++
  leavesGlobal28_09 ++
  leavesGlobal28_10 ++
  leavesGlobal28_11 ++
  leavesGlobal28_12 ++
  leavesGlobal28_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie28 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.leaf 28 2048) (.leaf 1052 2048)) (.node (.node (.node (.node (.leaf 540 16384) (.node (.leaf 8732 32768) (.leaf 25116 32768))) (.leaf 4636 8192)) (.node (.node (.leaf 2588 16384) (.leaf 10780 16384)) (.node (.leaf 6684 16384) (.node (.leaf 14876 32768) (.node (.leaf 31260 65536) (.leaf 64028 65536)))))) (.node (.node (.node (.leaf 1564 16384) (.leaf 9756 16384)) (.leaf 5660 8192)) (.node (.node (.leaf 3612 16384) (.leaf 11804 16384)) (.leaf 7708 8192))))) (.node (.node (.node (.node (.node (.leaf 284 16384) (.node (.leaf 8476 32768) (.node (.leaf 24860 65536) (.leaf 57628 65536)))) (.node (.leaf 4380 16384) (.leaf 12572 16384))) (.node (.node (.node (.leaf 2332 32768) (.leaf 18716 32768)) (.node (.node (.leaf 10524 65536) (.node (.leaf 43292 131072) (.leaf 108828 131072))) (.node (.leaf 26908 65536) (.leaf 59676 65536)))) (.node (.node (.node (.leaf 6428 65536) (.node (.leaf 39196 131072) (.leaf 104732 131072))) (.node (.leaf 22812 65536) (.leaf 55580 65536))) (.node (.node (.leaf 14620 65536) (.leaf 47388 65536)) (.node (.leaf 31004 65536) (.node (.leaf 63772 131072) (.leaf 129308 131072))))))) (.node (.node (.leaf 1308 8192) (.leaf 5404 8192)) (.node (.node (.node (.leaf 3356 32768) (.leaf 19740 32768)) (.leaf 11548 16384)) (.leaf 7452 8192)))) (.node (.node (.node (.leaf 796 8192) (.node (.leaf 4892 16384) (.node (.leaf 13084 32768) (.leaf 29468 32768)))) (.node (.leaf 2844 8192) (.leaf 6940 8192))) (.node (.node (.leaf 1820 8192) (.leaf 5916 8192)) (.node (.leaf 3868 8192) (.node (.leaf 7964 16384) (.leaf 16156 16384))))))) (.node (.node (.node (.leaf 156 2048) (.leaf 1180 2048)) (.node (.node (.node (.leaf 668 8192) (.node (.leaf 4764 16384) (.leaf 12956 16384))) (.leaf 2716 4096)) (.leaf 1692 2048))) (.node (.node (.node (.node (.node (.leaf 412 16384) (.node (.leaf 8604 32768) (.node (.node (.leaf 24988 131072) (.leaf 90524 131072)) (.node (.leaf 57756 131072) (.leaf 123292 131072))))) (.node (.node (.node (.leaf 4508 65536) (.node (.leaf 37276 131072) (.leaf 102812 131072))) (.node (.leaf 20892 65536) (.leaf 53660 65536))) (.node (.node (.leaf 12700 65536) (.node (.leaf 45468 131072) (.leaf 111004 131072))) (.leaf 29084 32768)))) (.node (.leaf 2460 8192) (.leaf 6556 8192))) (.leaf 1436 2048)) (.node (.node (.node (.leaf 924 8192) (.node (.node (.leaf 5020 32768) (.leaf 21404 32768)) (.node (.leaf 13212 32768) (.leaf 29596 32768)))) (.leaf 2972 4096)) (.node (.node (.leaf 1948 8192) (.node (.node (.leaf 6044 32768) (.node (.leaf 22428 65536) (.node (.leaf 55196 131072) (.leaf 120732 131072)))) (.leaf 14236 16384))) (.node (.leaf 3996 8192) (.leaf 8092 8192))))))) (.node (.node (.node (.node (.node (.leaf 92 4096) (.node (.node (.node (.leaf 2140 32768) (.leaf 18524 32768)) (.node (.node (.leaf 10332 65536) (.leaf 43100 65536)) (.leaf 26716 32768))) (.leaf 6236 8192))) (.node (.node (.leaf 1116 8192) (.leaf 5212 8192)) (.node (.node (.leaf 3164 16384) (.leaf 11356 16384)) (.leaf 7260 8192)))) (.node (.node (.node (.node (.leaf 604 16384) (.node (.leaf 8796 32768) (.leaf 25180 32768))) (.leaf 4700 8192)) (.node (.node (.leaf 2652 16384) (.leaf 10844 16384)) (.node (.node (.leaf 6748 32768) (.node (.leaf 23132 65536) (.leaf 55900 65536))) (.leaf 14940 16384)))) (.node (.node (.leaf 1628 8192) (.node (.leaf 5724 16384) (.leaf 13916 16384))) (.node (.leaf 3676 8192) (.leaf 7772 8192))))) (.node (.leaf 348 1024) (.node (.node (.leaf 860 4096) (.leaf 2908 4096)) (.leaf 1884 2048)))) (.node (.node (.node (.node (.node (.node (.leaf 220 16384) (.leaf 8412 16384)) (.leaf 4316 8192)) (.node (.node (.node (.node (.node (.leaf 2268 131072) (.leaf 67804 131072)) (.leaf 35036 65536)) (.node (.leaf 18652 65536) (.node (.leaf 51420 131072) (.leaf 116956 131072)))) (.node (.leaf 10460 32768) (.leaf 26844 32768))) (.node (.node (.node (.leaf 6364 65536) (.node (.node (.leaf 39132 262144) (.node (.leaf 170204 524288) (.node (.node (.leaf 432348 2097152) (.leaf 1480924 2097152)) (.leaf 956636 1048576)))) (.node (.leaf 104668 262144) (.node (.leaf 235740 524288) (.node (.node (.leaf 497884 2097152) (.node (.node (.leaf 1546460 8388608) (.leaf 5740764 8388608)) (.leaf 3643612 4194304))) (.node (.leaf 1022172 2097152) (.node (.leaf 2070748 4194304) (.node (.leaf 4167900 8388608) (.leaf 8362204 8388608))))))))) (.node (.node (.node (.leaf 22748 262144) (.leaf 153820 262144)) (.node (.leaf 88284 262144) (.leaf 219356 262144))) (.node (.node (.node (.leaf 55516 524288) (.leaf 317660 524288)) (.leaf 186588 262144)) (.leaf 121052 131072)))) (.node (.node (.node (.node (.node (.node (.leaf 14556 1048576) (.leaf 538844 1048576)) (.node (.node (.node (.leaf 276700 4194304) (.leaf 2373852 4194304)) (.leaf 1325276 2097152)) (.leaf 800988 1048576))) (.leaf 145628 262144)) (.node (.node (.leaf 80092 524288) (.leaf 342236 524288)) (.node (.node (.leaf 211164 1048576) (.leaf 735452 1048576)) (.node (.node (.leaf 473308 2097152) (.leaf 1521884 2097152)) (.leaf 997596 1048576))))) (.node (.node (.node (.leaf 47324 524288) (.leaf 309468 524288)) (.node (.node (.leaf 178396 1048576) (.leaf 702684 1048576)) (.leaf 440540 524288))) (.leaf 112860 131072))) (.node (.node (.node (.node (.node (.leaf 30940 1048576) (.node (.leaf 555228 2097152) (.leaf 1603804 2097152))) (.leaf 293084 524288)) (.node (.leaf 162012 524288) (.leaf 424156 524288))) (.node (.leaf 96476 262144) (.leaf 227548 262144))) (.node (.node (.node (.leaf 63708 524288) (.leaf 325852 524288)) (.leaf 194780 262144)) (.node (.leaf 129244 262144) (.node (.node (.leaf 260316 1048576) (.node (.leaf 784604 2097152) (.node (.node (.leaf 1833180 8388608) (.leaf 6027484 8388608)) (.leaf 3930332 4194304)))) (.node (.leaf 522460 1048576) (.node (.leaf 1046748 2097152) (.leaf 2095324 2097152))))))))))) (.node (.node (.node (.node (.node (.node (.leaf 1244 131072) (.node (.node (.leaf 66780 524288) (.leaf 328924 524288)) (.node (.node (.leaf 197852 1048576) (.leaf 722140 1048576)) (.leaf 459996 524288)))) (.leaf 34012 65536)) (.leaf 17628 32768)) (.node (.node (.leaf 9436 65536) (.leaf 42204 65536)) (.leaf 25820 32768))) (.node (.leaf 5340 16384) (.node (.node (.node (.leaf 13532 131072) (.leaf 79068 131072)) (.node (.node (.node (.node (.node (.leaf 46300 2097152) (.leaf 1094876 2097152)) (.node (.node (.leaf 570588 4194304) (.leaf 2667740 4194304)) (.node (.leaf 1619164 4194304) (.leaf 3716316 4194304)))) (.leaf 308444 524288)) (.leaf 177372 262144)) (.leaf 111836 131072))) (.node (.leaf 29916 65536) (.leaf 62684 65536))))) (.node (.leaf 3292 8192) (.node (.leaf 7388 16384) (.node (.node (.node (.leaf 15580 131072) (.leaf 81116 131072)) (.leaf 48348 65536)) (.node (.node (.leaf 31964 131072) (.node (.leaf 97500 262144) (.leaf 228572 262144))) (.node (.leaf 64732 131072) (.node (.node (.node (.leaf 130268 1048576) (.leaf 654556 1048576)) (.leaf 392412 524288)) (.node (.leaf 261340 524288) (.leaf 523484 524288)))))))))) (.node (.node (.node (.node (.node (.leaf 732 32768) (.node (.node (.leaf 17116 131072) (.leaf 82652 131072)) (.node (.leaf 49884 131072) (.node (.leaf 115420 262144) (.node (.node (.leaf 246492 1048576) (.leaf 770780 1048576)) (.leaf 508636 524288)))))) (.node (.leaf 8924 32768) (.node (.node (.node (.node (.leaf 25308 524288) (.leaf 287452 524288)) (.node (.leaf 156380 524288) (.leaf 418524 524288))) (.node (.leaf 90844 262144) (.leaf 221916 262144))) (.leaf 58076 65536)))) (.node (.leaf 4828 16384) (.leaf 13020 16384))) (.node (.leaf 2780 8192) (.leaf 6876 8192))) (.node (.leaf 1756 4096) (.node (.leaf 3804 8192) (.leaf 7900 8192))))) (.node (.node (.node (.node (.leaf 476 8192) (.node (.leaf 4572 16384) (.leaf 12764 16384))) (.leaf 2524 4096)) (.node (.node (.node (.node (.node (.leaf 1500 65536) (.node (.leaf 34268 131072) (.leaf 99804 131072))) (.node (.leaf 17884 65536) (.node (.leaf 50652 131072) (.leaf 116188 131072)))) (.leaf 9692 16384)) (.leaf 5596 8192)) (.leaf 3548 4096))) (.node (.node (.node (.node (.node (.leaf 988 32768) (.node (.leaf 17372 65536) (.node (.leaf 50140 131072) (.node (.leaf 115676 262144) (.node (.leaf 246748 524288) (.leaf 508892 524288)))))) (.node (.node (.leaf 9180 65536) (.leaf 41948 65536)) (.node (.node (.leaf 25564 131072) (.leaf 91100 131072)) (.leaf 58332 65536)))) (.node (.node (.node (.leaf 5084 65536) (.leaf 37852 65536)) (.node (.node (.leaf 21468 131072) (.node (.leaf 87004 262144) (.node (.leaf 218076 524288) (.leaf 480220 524288)))) (.node (.leaf 54236 131072) (.leaf 119772 131072)))) (.leaf 13276 16384))) (.leaf 3036 4096)) (.node (.node (.node (.leaf 2012 16384) (.node (.node (.node (.leaf 10204 131072) (.node (.leaf 75740 262144) (.leaf 206812 262144))) (.node (.leaf 42972 131072) (.leaf 108508 131072))) (.node (.leaf 26588 65536) (.node (.node (.leaf 59356 262144) (.leaf 190428 262144)) (.leaf 124892 131072))))) (.node (.node (.node (.leaf 6108 65536) (.leaf 38876 65536)) (.leaf 22492 32768)) (.leaf 14300 16384))) (.node (.node (.node (.leaf 4060 32768) (.node (.node (.leaf 20444 131072) (.leaf 85980 131072)) (.leaf 53212 65536))) (.leaf 12252 16384)) (.node (.node (.leaf 8156 32768) (.node (.leaf 24540 65536) (.leaf 57308 65536))) (.node (.node (.node (.leaf 16348 131072) (.leaf 81884 131072)) (.node (.node (.leaf 49116 262144) (.leaf 180188 262144)) (.leaf 114652 131072))) (.leaf 32732 32768)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 60 16384) (.leaf 8252 16384)) (.node (.leaf 4156 16384) (.node (.node (.leaf 12348 65536) (.leaf 45116 65536)) (.leaf 28732 32768)))) (.leaf 2108 4096)) (.node (.node (.node (.leaf 1084 16384) (.node (.leaf 9276 32768) (.leaf 25660 32768))) (.leaf 5180 8192)) (.node (.leaf 3132 8192) (.node (.node (.leaf 7228 32768) (.leaf 23612 32768)) (.leaf 15420 16384))))) (.node (.node (.node (.node (.leaf 572 16384) (.node (.leaf 8764 32768) (.leaf 25148 32768))) (.node (.node (.leaf 4668 32768) (.node (.node (.leaf 21052 131072) (.leaf 86588 131072)) (.node (.leaf 53820 131072) (.leaf 119356 131072)))) (.node (.leaf 12860 32768) (.leaf 29244 32768)))) (.node (.leaf 2620 8192) (.leaf 6716 8192))) (.node (.node (.node (.leaf 1596 16384) (.leaf 9788 16384)) (.leaf 5692 8192)) (.node (.leaf 3644 8192) (.node (.node (.leaf 7740 32768) (.leaf 24124 32768)) (.node (.node (.node (.leaf 15932 131072) (.leaf 81468 131072)) (.node (.node (.leaf 48700 262144) (.leaf 179772 262144)) (.node (.leaf 114236 262144) (.leaf 245308 262144)))) (.node (.node (.leaf 32316 131072) (.node (.node (.leaf 97852 524288) (.leaf 359996 524288)) (.node (.leaf 228924 524288) (.leaf 491068 524288)))) (.leaf 65084 65536)))))))) (.node (.node (.node (.node (.node (.leaf 316 16384) (.leaf 8508 16384)) (.node (.node (.leaf 4412 32768) (.leaf 20796 32768)) (.node (.leaf 12604 32768) (.leaf 28988 32768)))) (.leaf 2364 4096)) (.node (.leaf 1340 4096) (.leaf 3388 4096))) (.node (.node (.node (.node (.leaf 828 16384) (.node (.leaf 9020 32768) (.node (.node (.leaf 25404 131072) (.leaf 90940 131072)) (.node (.leaf 58172 131072) (.leaf 123708 131072))))) (.leaf 4924 8192)) (.leaf 2876 4096)) (.node (.node (.leaf 1852 8192) (.node (.node (.node (.node (.node (.leaf 5948 262144) (.leaf 137020 262144)) (.leaf 71484 131072)) (.leaf 38716 65536)) (.node (.node (.node (.leaf 22332 262144) (.leaf 153404 262144)) (.node (.node (.leaf 87868 524288) (.leaf 350012 524288)) (.node (.leaf 218940 524288) (.node (.leaf 481084 1048576) (.leaf 1005372 1048576))))) (.leaf 55100 65536))) (.node (.leaf 14140 32768) (.node (.leaf 30524 65536) (.leaf 63292 65536))))) (.node (.node (.leaf 3900 16384) (.node (.node (.node (.node (.node (.node (.leaf 12092 1048576) (.node (.leaf 536380 2097152) (.node (.leaf 1584956 4194304) (.node (.node (.leaf 3682108 16777216) (.leaf 12070716 16777216)) (.leaf 7876412 8388608))))) (.leaf 274236 524288)) (.leaf 143164 262144)) (.node (.node (.leaf 77628 524288) (.leaf 339772 524288)) (.leaf 208700 262144))) (.leaf 44860 65536)) (.leaf 28476 32768))) (.node (.leaf 7996 16384) (.node (.node (.leaf 16188 65536) (.leaf 48956 65536)) (.node (.leaf 32572 65536) (.node (.node (.node (.leaf 65340 524288) (.leaf 327484 524288)) (.node (.node (.leaf 196412 1048576) (.leaf 720700 1048576)) (.node (.node (.leaf 458556 2097152) (.leaf 1507132 2097152)) (.leaf 982844 1048576)))) (.leaf 130876 131072)))))))))) (.node (.node (.node (.node (.node (.leaf 188 8192) (.node (.node (.leaf 4284 32768) (.leaf 20668 32768)) (.leaf 12476 16384))) (.node (.node (.node (.node (.leaf 2236 65536) (.leaf 35004 65536)) (.leaf 18620 32768)) (.node (.leaf 10428 32768) (.node (.leaf 26812 65536) (.leaf 59580 65536)))) (.leaf 6332 8192))) (.node (.node (.node (.node (.leaf 1212 32768) (.leaf 17596 32768)) (.node (.node (.node (.leaf 9404 131072) (.leaf 74940 131072)) (.leaf 42172 65536)) (.leaf 25788 32768))) (.node (.leaf 5308 16384) (.node (.node (.leaf 13500 65536) (.leaf 46268 65536)) (.node (.node (.node (.leaf 29884 262144) (.leaf 160956 262144)) (.node (.leaf 95420 262144) (.leaf 226492 262144))) (.leaf 62652 65536))))) (.node (.node (.leaf 3260 16384) (.leaf 11452 16384)) (.node (.node (.node (.leaf 7356 65536) (.leaf 40124 65536)) (.leaf 23740 32768)) (.node (.node (.leaf 15548 65536) (.leaf 48316 65536)) (.leaf 31932 32768)))))) (.node (.node (.node (.node (.node (.leaf 700 32768) (.node (.node (.leaf 17084 131072) (.leaf 82620 131072)) (.node (.leaf 49852 131072) (.leaf 115388 131072)))) (.node (.node (.node (.leaf 8892 131072) (.leaf 74428 131072)) (.leaf 41660 65536)) (.leaf 25276 32768))) (.node (.leaf 4796 16384) (.leaf 12988 16384))) (.leaf 2748 4096)) (.node (.node (.leaf 1724 8192) (.node (.node (.leaf 5820 32768) (.leaf 22204 32768)) (.leaf 14012 16384))) (.leaf 3772 4096)))) (.node (.node (.node (.leaf 444 4096) (.node (.node (.leaf 2492 16384) (.leaf 10684 16384)) (.leaf 6588 8192))) (.node (.leaf 1468 4096) (.node (.node (.node (.leaf 3516 32768) (.leaf 19900 32768)) (.node (.node (.leaf 11708 65536) (.leaf 44476 65536)) (.leaf 28092 32768))) (.leaf 7612 8192)))) (.node (.node (.leaf 956 4096) (.node (.leaf 3004 8192) (.leaf 7100 8192))) (.node (.leaf 1980 4096) (.leaf 4028 4096)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 124 65536) (.leaf 32892 65536)) (.node (.leaf 16508 65536) (.node (.leaf 49276 131072) (.leaf 114812 131072)))) (.leaf 8316 16384)) (.leaf 4220 8192)) (.node (.leaf 2172 8192) (.leaf 6268 8192))) (.node (.node (.leaf 1148 8192) (.leaf 5244 8192)) (.node (.node (.node (.node (.node (.leaf 3196 131072) (.node (.leaf 68732 262144) (.leaf 199804 262144))) (.node (.leaf 35964 131072) (.leaf 101500 131072))) (.node (.leaf 19580 65536) (.leaf 52348 65536))) (.leaf 11388 16384)) (.node (.node (.leaf 7292 32768) (.leaf 23676 32768)) (.node (.leaf 15484 32768) (.node (.leaf 31868 65536) (.leaf 64636 65536))))))) (.node (.node (.node (.node (.leaf 636 16384) (.leaf 8828 16384)) (.leaf 4732 8192)) (.leaf 2684 4096)) (.node (.node (.node (.leaf 1660 16384) (.leaf 9852 16384)) (.leaf 5756 8192)) (.leaf 3708 4096)))) (.node (.node (.node (.node (.node (.leaf 380 16384) (.leaf 8572 16384)) (.node (.leaf 4476 16384) (.leaf 12668 16384))) (.node (.node (.node (.node (.node (.leaf 2428 131072) (.leaf 67964 131072)) (.node (.leaf 35196 131072) (.leaf 100732 131072))) (.leaf 18812 32768)) (.leaf 10620 16384)) (.leaf 6524 8192))) (.node (.node (.node (.node (.node (.leaf 1404 65536) (.leaf 34172 65536)) (.leaf 17788 32768)) (.leaf 9596 16384)) (.node (.leaf 5500 16384) (.leaf 13692 16384))) (.node (.leaf 3452 8192) (.node (.node (.leaf 7548 32768) (.leaf 23932 32768)) (.leaf 15740 16384))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 892 131072) (.node (.node (.leaf 66428 524288) (.leaf 328572 524288)) (.leaf 197500 262144))) (.leaf 33660 65536)) (.leaf 17276 32768)) (.node (.leaf 9084 32768) (.node (.node (.leaf 25468 131072) (.leaf 91004 131072)) (.leaf 58236 65536)))) (.node (.leaf 4988 16384) (.leaf 13180 16384))) (.node (.leaf 2940 8192) (.leaf 7036 8192))) (.node (.node (.node (.node (.leaf 1916 32768) (.leaf 18300 32768)) (.node (.leaf 10108 32768) (.leaf 26492 32768))) (.node (.leaf 6012 16384) (.leaf 14204 16384))) (.node (.node (.node (.leaf 3964 32768) (.node (.node (.leaf 20348 131072) (.leaf 85884 131072)) (.node (.leaf 53116 131072) (.leaf 118652 131072)))) (.leaf 12156 16384)) (.node (.node (.node (.leaf 8060 65536) (.leaf 40828 65536)) (.node (.leaf 24444 65536) (.leaf 57212 65536))) (.node (.leaf 16252 32768) (.leaf 32636 32768)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 252 32768) (.leaf 16636 32768)) (.leaf 8444 16384)) (.leaf 4348 8192)) (.node (.leaf 2300 8192) (.node (.leaf 6396 16384) (.node (.leaf 14588 32768) (.leaf 30972 32768))))) (.node (.leaf 1276 4096) (.leaf 3324 4096))) (.node (.leaf 764 2048) (.node (.leaf 1788 4096) (.node (.node (.leaf 3836 16384) (.leaf 12028 16384)) (.node (.node (.node (.node (.leaf 7932 131072) (.node (.leaf 73468 262144) (.leaf 204540 262144))) (.leaf 40700 65536)) (.node (.leaf 24316 65536) (.node (.leaf 57084 131072) (.leaf 122620 131072)))) (.leaf 16124 16384)))))) (.node (.node (.node (.node (.node (.leaf 508 16384) (.node (.leaf 8700 32768) (.leaf 25084 32768))) (.node (.leaf 4604 16384) (.leaf 12796 16384))) (.leaf 2556 4096)) (.leaf 1532 2048)) (.node (.node (.leaf 1020 4096) (.node (.leaf 3068 8192) (.leaf 7164 8192))) (.node (.leaf 2044 4096) (.leaf 4092 4096))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check28 : coverTrie28.check 28 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie28_cylinders :
    coverTrie28.cylinders =
      leavesGroup28.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup28_shape :
    (leavesGroup28.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup28, leavesGlobal28_01, leavesGlobal28_02, leavesGlobal28_03, leavesGlobal28_04, leavesGlobal28_05, leavesGlobal28_06, leavesGlobal28_07, leavesGlobal28_08, leavesGlobal28_09, leavesGlobal28_10, leavesGlobal28_11, leavesGlobal28_12, leavesGlobal28_13, List.all_append,
    leavesGlobal_shape_of leavesChunk28_01_shape.2 table28_01_shape,
    leavesGlobal_shape_of leavesChunk28_02_shape.2 table28_02_shape,
    leavesGlobal_shape_of leavesChunk28_03_shape.2 table28_03_shape,
    leavesGlobal_shape_of leavesChunk28_04_shape.2 table28_04_shape,
    leavesGlobal_shape_of leavesChunk28_05_shape.2 table28_05_shape,
    leavesGlobal_shape_of leavesChunk28_06_shape.2 table28_06_shape,
    leavesGlobal_shape_of leavesChunk28_07_shape.2 table28_07_shape,
    leavesGlobal_shape_of leavesChunk28_08_shape.2 table28_08_shape,
    leavesGlobal_shape_of leavesChunk28_09_shape.2 table28_09_shape,
    leavesGlobal_shape_of leavesChunk28_10_shape.2 table28_10_shape,
    leavesGlobal_shape_of leavesChunk28_11_shape.2 table28_11_shape,
    leavesGlobal_shape_of leavesChunk28_12_shape.2 table28_12_shape,
    leavesGlobal_shape_of leavesChunk28_13_shape.2 table28_13_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global28 :
    (leavesGroup28.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup28, List.all_append,
    leavesGlobal28_01_all endsAt endsAt_natAbs table28_01_endsAt,
    leavesGlobal28_02_all endsAt endsAt_natAbs table28_02_endsAt,
    leavesGlobal28_03_all endsAt endsAt_natAbs table28_03_endsAt,
    leavesGlobal28_04_all endsAt endsAt_natAbs table28_04_endsAt,
    leavesGlobal28_05_all endsAt endsAt_natAbs table28_05_endsAt,
    leavesGlobal28_06_all endsAt endsAt_natAbs table28_06_endsAt,
    leavesGlobal28_07_all endsAt endsAt_natAbs table28_07_endsAt,
    leavesGlobal28_08_all endsAt endsAt_natAbs table28_08_endsAt,
    leavesGlobal28_09_all endsAt endsAt_natAbs table28_09_endsAt,
    leavesGlobal28_10_all endsAt endsAt_natAbs table28_10_endsAt,
    leavesGlobal28_11_all endsAt endsAt_natAbs table28_11_endsAt,
    leavesGlobal28_12_all endsAt endsAt_natAbs table28_12_endsAt,
    leavesGlobal28_13_all endsAt endsAt_natAbs table28_13_endsAt, Bool.and_self]

theorem path_all_group28 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 28) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie28) (r := 28)
      (d := 5) (z := z) trie_check28 hz
  rw [coverTrie28_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup28_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global28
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

#print axioms trie_check28
#print axioms coverTrie28_cylinders
#print axioms leavesGroup28_shape
#print axioms all_leaves_global28
#print axioms path_all_group28

end R329Forest
