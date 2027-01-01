/- R329 forest cover group 30 (z % 32 = 30):
   602 leaves in 13 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group30Part1
import Collatz.Community.Ledger.R329Group30Part2
import Collatz.Community.Ledger.R329Group30Part3
import Collatz.Community.Ledger.R329Group30Part4
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup30 : List (Nat × Nat × List Int) :=
  leavesGlobal30_01 ++
  leavesGlobal30_02 ++
  leavesGlobal30_03 ++
  leavesGlobal30_04 ++
  leavesGlobal30_05 ++
  leavesGlobal30_06 ++
  leavesGlobal30_07 ++
  leavesGlobal30_08 ++
  leavesGlobal30_09 ++
  leavesGlobal30_10 ++
  leavesGlobal30_11 ++
  leavesGlobal30_12 ++
  leavesGlobal30_13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie30 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 30 131072) (.node (.node (.node (.leaf 65566 1048576) (.leaf 589854 1048576)) (.leaf 327710 524288)) (.node (.leaf 196638 524288) (.node (.node (.leaf 458782 2097152) (.leaf 1507358 2097152)) (.leaf 983070 1048576))))) (.leaf 32798 65536)) (.node (.leaf 16414 65536) (.leaf 49182 65536))) (.node (.node (.node (.node (.leaf 8222 262144) (.node (.leaf 139294 524288) (.leaf 401438 524288))) (.leaf 73758 131072)) (.leaf 40990 65536)) (.node (.leaf 24606 65536) (.node (.node (.node (.node (.leaf 57374 1048576) (.leaf 581662 1048576)) (.leaf 319518 524288)) (.node (.leaf 188446 524288) (.node (.leaf 450590 1048576) (.node (.leaf 974878 2097152) (.node (.leaf 2023454 4194304) (.node (.leaf 4120606 8388608) (.leaf 8314910 8388608))))))) (.node (.leaf 122910 262144) (.leaf 253982 262144)))))) (.node (.node (.node (.leaf 4126 65536) (.leaf 36894 65536)) (.leaf 20510 32768)) (.node (.node (.leaf 12318 65536) (.node (.node (.node (.leaf 45086 524288) (.leaf 307230 524288)) (.node (.leaf 176158 524288) (.leaf 438302 524288))) (.node (.node (.node (.leaf 110622 1048576) (.leaf 634910 1048576)) (.leaf 372766 524288)) (.node (.leaf 241694 524288) (.node (.node (.leaf 503838 2097152) (.leaf 1552414 2097152)) (.leaf 1028126 1048576)))))) (.node (.node (.node (.node (.node (.leaf 28702 1048576) (.leaf 552990 1048576)) (.leaf 290846 524288)) (.node (.leaf 159774 524288) (.leaf 421918 524288))) (.leaf 94238 131072)) (.node (.node (.node (.node (.node (.leaf 61470 2097152) (.leaf 1110046 2097152)) (.node (.leaf 585758 2097152) (.node (.leaf 1634334 4194304) (.leaf 3731486 4194304)))) (.node (.node (.node (.node (.node (.leaf 323614 16777216) (.leaf 8712222 16777216)) (.leaf 4517918 8388608)) (.leaf 2420766 4194304)) (.node (.leaf 1372190 4194304) (.node (.node (.leaf 3469342 16777216) (.leaf 11857950 16777216)) (.leaf 7663646 8388608)))) (.node (.node (.node (.leaf 847902 8388608) (.node (.leaf 5042206 16777216) (.leaf 13430814 16777216))) (.leaf 2945054 4194304)) (.node (.leaf 1896478 4194304) (.node (.node (.leaf 3993630 16777216) (.node (.node (.leaf 12382238 67108864) (.leaf 45936670 67108864)) (.node (.leaf 29159454 67108864) (.leaf 62713886 67108864)))) (.node (.leaf 8187934 16777216) (.node (.leaf 16576542 33554432) (.leaf 33353758 33554432)))))))) (.leaf 192542 262144)) (.node (.node (.node (.leaf 127006 1048576) (.node (.leaf 651294 2097152) (.node (.leaf 1699870 4194304) (.leaf 3797022 4194304)))) (.node (.leaf 389150 1048576) (.node (.leaf 913438 2097152) (.node (.leaf 1962014 4194304) (.node (.leaf 4059166 8388608) (.leaf 8253470 8388608)))))) (.node (.leaf 258078 524288) (.node (.node (.leaf 520222 2097152) (.node (.node (.leaf 1568798 8388608) (.node (.leaf 5763102 16777216) (.leaf 14151710 16777216))) (.node (.leaf 3665950 8388608) (.leaf 7860254 8388608)))) (.node (.node (.node (.leaf 1044510 8388608) (.leaf 5238814 8388608)) (.node (.node (.leaf 3141662 16777216) (.leaf 11530270 16777216)) (.leaf 7335966 8388608))) (.node (.node (.leaf 2093086 8388608) (.leaf 6287390 8388608)) (.node (.leaf 4190238 8388608) (.leaf 8384542 8388608)))))))))))) (.node (.leaf 2078 8192) (.node (.node (.leaf 6174 32768) (.node (.node (.node (.leaf 22558 262144) (.leaf 153630 262144)) (.node (.leaf 88094 262144) (.leaf 219166 262144))) (.leaf 55326 65536))) (.node (.node (.leaf 14366 65536) (.node (.node (.leaf 47134 262144) (.node (.node (.leaf 178206 1048576) (.leaf 702494 1048576)) (.node (.leaf 440350 1048576) (.node (.leaf 964638 2097152) (.leaf 2013214 2097152))))) (.leaf 112670 131072))) (.leaf 30750 32768))))) (.node (.node (.leaf 1054 8192) (.node (.node (.node (.node (.node (.node (.leaf 5150 524288) (.node (.leaf 267294 1048576) (.leaf 791582 1048576))) (.leaf 136222 262144)) (.leaf 70686 131072)) (.node (.leaf 37918 131072) (.leaf 103454 131072))) (.node (.leaf 21534 65536) (.node (.leaf 54302 131072) (.leaf 119838 131072)))) (.node (.leaf 13342 32768) (.node (.leaf 29726 65536) (.node (.node (.leaf 62494 262144) (.node (.leaf 193566 524288) (.leaf 455710 524288))) (.leaf 128030 131072)))))) (.node (.node (.node (.node (.leaf 3102 65536) (.node (.leaf 35870 131072) (.leaf 101406 131072))) (.leaf 19486 32768)) (.node (.node (.leaf 11294 65536) (.node (.leaf 44062 131072) (.node (.leaf 109598 262144) (.leaf 240670 262144)))) (.leaf 27678 32768))) (.node (.node (.node (.node (.node (.node (.leaf 7198 524288) (.leaf 269342 524288)) (.node (.node (.leaf 138270 1048576) (.leaf 662558 1048576)) (.node (.leaf 400414 1048576) (.node (.leaf 924702 2097152) (.leaf 1973278 2097152))))) (.leaf 72734 131072)) (.leaf 39966 65536)) (.node (.node (.node (.node (.node (.leaf 23582 1048576) (.node (.leaf 547870 2097152) (.leaf 1596446 2097152))) (.leaf 285726 524288)) (.leaf 154654 262144)) (.leaf 89118 131072)) (.leaf 56350 65536))) (.node (.node (.leaf 15390 65536) (.node (.leaf 48158 131072) (.node (.node (.leaf 113694 524288) (.node (.leaf 375838 1048576) (.leaf 900126 1048576))) (.leaf 244766 262144)))) (.node (.node (.leaf 31774 131072) (.leaf 97310 131072)) (.node (.node (.leaf 64542 262144) (.leaf 195614 262144)) (.node (.leaf 130078 262144) (.leaf 261150 262144))))))))) (.node (.node (.node (.node (.leaf 542 16384) (.leaf 8734 16384)) (.node (.node (.leaf 4638 32768) (.leaf 21022 32768)) (.leaf 12830 16384))) (.leaf 2590 4096)) (.node (.node (.node (.leaf 1566 16384) (.node (.node (.leaf 9758 65536) (.node (.leaf 42526 131072) (.leaf 108062 131072))) (.leaf 26142 32768))) (.node (.leaf 5662 16384) (.node (.node (.leaf 13854 65536) (.leaf 46622 65536)) (.leaf 30238 32768)))) (.node (.leaf 3614 8192) (.leaf 7710 8192))))) (.leaf 286 512)) (.node (.node (.node (.node (.leaf 158 4096) (.node (.leaf 2206 8192) (.leaf 6302 8192))) (.node (.node (.node (.leaf 1182 16384) (.node (.leaf 9374 32768) (.leaf 25758 32768))) (.leaf 5278 8192)) (.node (.node (.leaf 3230 16384) (.node (.leaf 11422 32768) (.leaf 27806 32768))) (.leaf 7326 8192)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 670 131072) (.node (.node (.leaf 66206 524288) (.leaf 328350 524288)) (.leaf 197278 262144))) (.leaf 33438 65536)) (.node (.leaf 17054 65536) (.node (.leaf 49822 131072) (.leaf 115358 131072)))) (.node (.node (.node (.leaf 8862 131072) (.node (.node (.leaf 74398 524288) (.leaf 336542 524288)) (.leaf 205470 262144))) (.node (.node (.leaf 41630 262144) (.leaf 172702 262144)) (.node (.node (.leaf 107166 524288) (.leaf 369310 524288)) (.node (.leaf 238238 524288) (.leaf 500382 524288))))) (.node (.leaf 25246 65536) (.leaf 58014 65536)))) (.node (.node (.node (.leaf 4766 65536) (.node (.leaf 37534 131072) (.node (.node (.leaf 103070 524288) (.leaf 365214 524288)) (.node (.node (.leaf 234142 1048576) (.node (.leaf 758430 2097152) (.leaf 1807006 2097152))) (.leaf 496286 524288))))) (.leaf 21150 32768)) (.leaf 12958 16384))) (.node (.node (.node (.node (.leaf 2718 65536) (.leaf 35486 65536)) (.node (.leaf 19102 65536) (.leaf 51870 65536))) (.leaf 10910 16384)) (.node (.node (.leaf 6814 32768) (.node (.node (.node (.leaf 23198 262144) (.node (.node (.leaf 154270 1048576) (.leaf 678558 1048576)) (.leaf 416414 524288))) (.leaf 88734 131072)) (.node (.node (.leaf 55966 262144) (.node (.leaf 187038 524288) (.leaf 449182 524288))) (.leaf 121502 131072)))) (.node (.node (.leaf 15006 65536) (.node (.leaf 47774 131072) (.leaf 113310 131072))) (.node (.node (.leaf 31390 131072) (.leaf 96926 131072)) (.leaf 64158 65536)))))) (.node (.node (.node (.leaf 1694 16384) (.leaf 9886 16384)) (.node (.node (.leaf 5790 32768) (.node (.leaf 22174 65536) (.leaf 54942 65536))) (.node (.leaf 13982 32768) (.leaf 30366 32768)))) (.node (.leaf 3742 8192) (.leaf 7838 8192))))) (.node (.node (.leaf 414 2048) (.node (.node (.node (.node (.node (.node (.leaf 1438 131072) (.leaf 66974 131072)) (.leaf 34206 65536)) (.node (.node (.node (.node (.node (.leaf 17822 1048576) (.leaf 542110 1048576)) (.leaf 279966 524288)) (.node (.leaf 148894 524288) (.leaf 411038 524288))) (.leaf 83358 131072)) (.leaf 50590 65536))) (.leaf 9630 16384)) (.node (.node (.leaf 5534 32768) (.node (.node (.leaf 21918 131072) (.node (.leaf 87454 262144) (.leaf 218526 262144))) (.node (.leaf 54686 131072) (.leaf 120222 131072)))) (.node (.node (.node (.node (.node (.leaf 13726 524288) (.leaf 275870 524288)) (.node (.leaf 144798 524288) (.node (.leaf 406942 1048576) (.node (.leaf 931230 2097152) (.leaf 1979806 2097152))))) (.leaf 79262 131072)) (.node (.node (.leaf 46494 262144) (.node (.node (.leaf 177566 1048576) (.leaf 701854 1048576)) (.leaf 439710 524288))) (.leaf 112030 131072))) (.leaf 30110 32768)))) (.node (.leaf 3486 8192) (.node (.node (.node (.leaf 7582 65536) (.leaf 40350 65536)) (.node (.leaf 23966 65536) (.node (.leaf 56734 131072) (.leaf 122270 131072)))) (.node (.leaf 15774 32768) (.leaf 32158 32768)))))) (.node (.node (.node (.node (.leaf 926 16384) (.node (.leaf 9118 32768) (.leaf 25502 32768))) (.leaf 5022 8192)) (.node (.leaf 2974 8192) (.leaf 7070 8192))) (.node (.node (.node (.node (.node (.node (.leaf 1950 131072) (.leaf 67486 131072)) (.leaf 34718 65536)) (.leaf 18334 32768)) (.node (.node (.leaf 10142 65536) (.leaf 42910 65536)) (.node (.node (.leaf 26526 131072) (.leaf 92062 131072)) (.leaf 59294 65536)))) (.leaf 6046 8192)) (.leaf 3998 4096)))))) (.node (.node (.node (.node (.node (.node (.leaf 94 8192) (.leaf 4190 8192)) (.leaf 2142 4096)) (.node (.leaf 1118 4096) (.node (.node (.node (.leaf 3166 32768) (.node (.leaf 19550 65536) (.leaf 52318 65536))) (.node (.node (.leaf 11358 65536) (.node (.leaf 44126 131072) (.leaf 109662 131072))) (.leaf 27742 32768))) (.node (.node (.leaf 7262 32768) (.leaf 23646 32768)) (.leaf 15454 16384))))) (.node (.node (.leaf 606 4096) (.node (.node (.node (.node (.leaf 2654 65536) (.node (.leaf 35422 131072) (.leaf 100958 131072))) (.node (.node (.node (.leaf 19038 262144) (.node (.leaf 150110 524288) (.leaf 412254 524288))) (.leaf 84574 131072)) (.node (.leaf 51806 131072) (.leaf 117342 131072)))) (.node (.node (.node (.leaf 10846 131072) (.leaf 76382 131072)) (.leaf 43614 65536)) (.node (.leaf 27230 65536) (.node (.leaf 59998 131072) (.leaf 125534 131072))))) (.node (.node (.node (.leaf 6750 65536) (.node (.leaf 39518 131072) (.node (.leaf 105054 262144) (.leaf 236126 262144)))) (.leaf 23134 32768)) (.node (.node (.leaf 14942 65536) (.leaf 47710 65536)) (.node (.leaf 31326 65536) (.leaf 64094 65536)))))) (.node (.leaf 1630 4096) (.node (.leaf 3678 8192) (.leaf 7774 8192))))) (.node (.node (.leaf 350 2048) (.leaf 1374 2048)) (.node (.node (.leaf 862 4096) (.leaf 2910 4096)) (.node (.node (.leaf 1886 8192) (.node (.leaf 5982 16384) (.leaf 14174 16384))) (.node (.node (.leaf 3934 16384) (.leaf 12126 16384)) (.node (.leaf 8030 16384) (.leaf 16222 16384))))))) (.node (.node (.leaf 222 1024) (.node (.leaf 734 2048) (.node (.leaf 1758 4096) (.leaf 3806 4096)))) (.node (.node (.leaf 478 2048) (.leaf 1502 2048)) (.node (.leaf 990 2048) (.node (.leaf 2014 4096) (.leaf 4062 4096))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 62 8192) (.node (.leaf 4158 16384) (.leaf 12350 16384))) (.node (.leaf 2110 8192) (.leaf 6206 8192))) (.node (.node (.node (.leaf 1086 16384) (.leaf 9278 16384)) (.leaf 5182 8192)) (.node (.node (.node (.node (.node (.leaf 3134 131072) (.leaf 68670 131072)) (.leaf 35902 65536)) (.leaf 19518 32768)) (.node (.node (.node (.node (.leaf 11326 262144) (.node (.leaf 142398 524288) (.leaf 404542 524288))) (.leaf 76862 131072)) (.leaf 44094 65536)) (.node (.node (.node (.node (.leaf 27710 524288) (.leaf 289854 524288)) (.leaf 158782 262144)) (.node (.leaf 93246 262144) (.leaf 224318 262144))) (.node (.leaf 60478 131072) (.leaf 126014 131072))))) (.node (.node (.node (.leaf 7230 65536) (.node (.leaf 39998 131072) (.node (.leaf 105534 262144) (.leaf 236606 262144)))) (.node (.node (.leaf 23614 131072) (.node (.node (.leaf 89150 524288) (.leaf 351294 524288)) (.leaf 220222 262144))) (.node (.leaf 56382 131072) (.leaf 121918 131072)))) (.leaf 15422 16384))))) (.node (.node (.node (.node (.node (.leaf 574 32768) (.leaf 16958 32768)) (.node (.node (.leaf 8766 65536) (.node (.leaf 41534 131072) (.leaf 107070 131072))) (.node (.leaf 25150 65536) (.leaf 57918 65536)))) (.node (.node (.node (.leaf 4670 65536) (.leaf 37438 65536)) (.node (.leaf 21054 65536) (.node (.leaf 53822 131072) (.leaf 119358 131072)))) (.node (.leaf 12862 32768) (.leaf 29246 32768)))) (.node (.node (.node (.leaf 2622 32768) (.leaf 19006 32768)) (.node (.leaf 10814 32768) (.node (.leaf 27198 65536) (.node (.leaf 59966 131072) (.node (.leaf 125502 262144) (.leaf 256574 262144)))))) (.node (.node (.node (.leaf 6718 65536) (.leaf 39486 65536)) (.leaf 23102 32768)) (.node (.node (.leaf 14910 65536) (.leaf 47678 65536)) (.node (.leaf 31294 65536) (.leaf 64062 65536)))))) (.leaf 1598 2048))) (.node (.leaf 318 1024) (.node (.node (.node (.leaf 830 8192) (.leaf 4926 8192)) (.leaf 2878 4096)) (.node (.node (.leaf 1854 8192) (.leaf 5950 8192)) (.leaf 3902 4096))))) (.node (.node (.leaf 190 1024) (.node (.leaf 702 2048) (.node (.node (.node (.leaf 1726 16384) (.node (.leaf 9918 32768) (.leaf 26302 32768))) (.node (.leaf 5822 16384) (.node (.leaf 14014 32768) (.node (.leaf 30398 65536) (.node (.leaf 63166 131072) (.leaf 128702 131072)))))) (.leaf 3774 4096)))) (.node (.node (.leaf 446 2048) (.node (.node (.node (.node (.leaf 1470 32768) (.leaf 17854 32768)) (.node (.node (.node (.leaf 9662 131072) (.leaf 75198 131072)) (.leaf 42430 65536)) (.leaf 26046 32768))) (.node (.node (.node (.leaf 5566 65536) (.node (.leaf 38334 131072) (.node (.node (.leaf 103870 524288) (.leaf 366014 524288)) (.leaf 234942 262144)))) (.node (.leaf 21950 65536) (.node (.leaf 54718 131072) (.leaf 120254 131072)))) (.leaf 13758 16384))) (.node (.node (.node (.leaf 3518 32768) (.node (.leaf 19902 65536) (.leaf 52670 65536))) (.leaf 11710 16384)) (.node (.leaf 7614 16384) (.node (.node (.leaf 15806 65536) (.node (.node (.leaf 48574 262144) (.node (.leaf 179646 524288) (.leaf 441790 524288))) (.node (.leaf 114110 262144) (.leaf 245182 262144)))) (.leaf 32190 32768)))))) (.node (.node (.node (.leaf 958 8192) (.node (.node (.node (.node (.leaf 5054 131072) (.leaf 70590 131072)) (.leaf 37822 65536)) (.leaf 21438 32768)) (.node (.leaf 13246 32768) (.leaf 29630 32768)))) (.node (.leaf 3006 8192) (.node (.leaf 7102 16384) (.node (.node (.leaf 15294 65536) (.node (.leaf 48062 131072) (.leaf 113598 131072))) (.node (.leaf 31678 65536) (.leaf 64446 65536)))))) (.node (.node (.node (.leaf 1982 16384) (.node (.leaf 10174 32768) (.leaf 26558 32768))) (.node (.node (.leaf 6078 32768) (.node (.leaf 22462 65536) (.leaf 55230 65536))) (.leaf 14270 16384))) (.leaf 4030 4096)))))) (.node (.node (.node (.leaf 126 1024) (.node (.leaf 638 2048) (.node (.leaf 1662 4096) (.leaf 3710 4096)))) (.node (.node (.node (.node (.node (.node (.leaf 382 32768) (.leaf 16766 32768)) (.node (.node (.leaf 8574 65536) (.node (.leaf 41342 131072) (.leaf 106878 131072))) (.node (.node (.leaf 24958 131072) (.leaf 90494 131072)) (.leaf 57726 65536)))) (.leaf 4478 8192)) (.node (.node (.node (.leaf 2430 32768) (.leaf 18814 32768)) (.node (.node (.leaf 10622 65536) (.leaf 43390 65536)) (.node (.leaf 27006 65536) (.node (.leaf 59774 131072) (.leaf 125310 131072))))) (.node (.leaf 6526 16384) (.node (.node (.node (.leaf 14718 131072) (.leaf 80254 131072)) (.leaf 47486 65536)) (.node (.node (.leaf 31102 131072) (.leaf 96638 131072)) (.leaf 63870 65536)))))) (.leaf 1406 2048)) (.node (.node (.node (.node (.node (.node (.leaf 894 65536) (.node (.node (.leaf 33662 262144) (.node (.leaf 164734 524288) (.node (.leaf 426878 1048576) (.leaf 951166 1048576)))) (.leaf 99198 131072))) (.leaf 17278 32768)) (.leaf 9086 16384)) (.leaf 4990 8192)) (.node (.leaf 2942 8192) (.node (.leaf 7038 16384) (.node (.node (.leaf 15230 65536) (.node (.leaf 47998 131072) (.node (.leaf 113534 262144) (.node (.leaf 244606 524288) (.leaf 506750 524288))))) (.node (.node (.node (.leaf 31614 262144) (.leaf 162686 262144)) (.node (.leaf 97150 262144) (.leaf 228222 262144))) (.leaf 64382 65536)))))) (.node (.leaf 1918 4096) (.node (.node (.node (.node (.leaf 3966 65536) (.leaf 36734 65536)) (.leaf 20350 32768)) (.node (.leaf 12158 32768) (.node (.node (.leaf 28542 131072) (.leaf 94078 131072)) (.leaf 61310 65536)))) (.node (.node (.leaf 8062 32768) (.node (.node (.leaf 24446 131072) (.leaf 89982 131072)) (.leaf 57214 65536))) (.node (.node (.node (.leaf 16254 131072) (.node (.leaf 81790 262144) (.leaf 212862 262144))) (.node (.leaf 49022 131072) (.leaf 114558 131072))) (.leaf 32638 32768)))))))) (.node (.node (.node (.node (.leaf 254 4096) (.node (.leaf 2302 8192) (.node (.node (.leaf 6398 32768) (.leaf 22782 32768)) (.node (.node (.leaf 14590 65536) (.leaf 47358 65536)) (.leaf 30974 32768))))) (.node (.leaf 1278 4096) (.leaf 3326 4096))) (.node (.leaf 766 2048) (.node (.node (.leaf 1790 8192) (.node (.leaf 5886 16384) (.leaf 14078 16384))) (.node (.leaf 3838 8192) (.node (.leaf 7934 16384) (.leaf 16126 16384)))))) (.node (.node (.node (.node (.leaf 510 8192) (.leaf 4606 8192)) (.leaf 2558 4096)) (.node (.leaf 1534 4096) (.node (.leaf 3582 8192) (.node (.node (.leaf 7678 32768) (.leaf 24062 32768)) (.leaf 15870 16384))))) (.leaf 1022 1024))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check30 : coverTrie30.check 30 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie30_cylinders :
    coverTrie30.cylinders =
      leavesGroup30.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup30_shape :
    (leavesGroup30.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup30, leavesGlobal30_01, leavesGlobal30_02, leavesGlobal30_03, leavesGlobal30_04, leavesGlobal30_05, leavesGlobal30_06, leavesGlobal30_07, leavesGlobal30_08, leavesGlobal30_09, leavesGlobal30_10, leavesGlobal30_11, leavesGlobal30_12, leavesGlobal30_13, List.all_append,
    leavesGlobal_shape_of leavesChunk30_01_shape.2 table30_01_shape,
    leavesGlobal_shape_of leavesChunk30_02_shape.2 table30_02_shape,
    leavesGlobal_shape_of leavesChunk30_03_shape.2 table30_03_shape,
    leavesGlobal_shape_of leavesChunk30_04_shape.2 table30_04_shape,
    leavesGlobal_shape_of leavesChunk30_05_shape.2 table30_05_shape,
    leavesGlobal_shape_of leavesChunk30_06_shape.2 table30_06_shape,
    leavesGlobal_shape_of leavesChunk30_07_shape.2 table30_07_shape,
    leavesGlobal_shape_of leavesChunk30_08_shape.2 table30_08_shape,
    leavesGlobal_shape_of leavesChunk30_09_shape.2 table30_09_shape,
    leavesGlobal_shape_of leavesChunk30_10_shape.2 table30_10_shape,
    leavesGlobal_shape_of leavesChunk30_11_shape.2 table30_11_shape,
    leavesGlobal_shape_of leavesChunk30_12_shape.2 table30_12_shape,
    leavesGlobal_shape_of leavesChunk30_13_shape.2 table30_13_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global30 :
    (leavesGroup30.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup30, List.all_append,
    leavesGlobal30_01_all endsAt endsAt_natAbs table30_01_endsAt,
    leavesGlobal30_02_all endsAt endsAt_natAbs table30_02_endsAt,
    leavesGlobal30_03_all endsAt endsAt_natAbs table30_03_endsAt,
    leavesGlobal30_04_all endsAt endsAt_natAbs table30_04_endsAt,
    leavesGlobal30_05_all endsAt endsAt_natAbs table30_05_endsAt,
    leavesGlobal30_06_all endsAt endsAt_natAbs table30_06_endsAt,
    leavesGlobal30_07_all endsAt endsAt_natAbs table30_07_endsAt,
    leavesGlobal30_08_all endsAt endsAt_natAbs table30_08_endsAt,
    leavesGlobal30_09_all endsAt endsAt_natAbs table30_09_endsAt,
    leavesGlobal30_10_all endsAt endsAt_natAbs table30_10_endsAt,
    leavesGlobal30_11_all endsAt endsAt_natAbs table30_11_endsAt,
    leavesGlobal30_12_all endsAt endsAt_natAbs table30_12_endsAt,
    leavesGlobal30_13_all endsAt endsAt_natAbs table30_13_endsAt, Bool.and_self]

theorem path_all_group30 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 30) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie30) (r := 30)
      (d := 5) (z := z) trie_check30 hz
  rw [coverTrie30_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup30_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global30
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

#print axioms trie_check30
#print axioms coverTrie30_cylinders
#print axioms leavesGroup30_shape
#print axioms all_leaves_global30
#print axioms path_all_group30

end R329Forest
