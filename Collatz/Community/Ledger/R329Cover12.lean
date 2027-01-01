/- R329 forest cover group 12 (z % 32 = 12):
   720 leaves in 15 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group12Part1
import Collatz.Community.Ledger.R329Group12Part2
import Collatz.Community.Ledger.R329Group12Part3
import Collatz.Community.Ledger.R329Group12Part4
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup12 : List (Nat × Nat × List Int) :=
  leavesGlobal12_01 ++
  leavesGlobal12_02 ++
  leavesGlobal12_03 ++
  leavesGlobal12_04 ++
  leavesGlobal12_05 ++
  leavesGlobal12_06 ++
  leavesGlobal12_07 ++
  leavesGlobal12_08 ++
  leavesGlobal12_09 ++
  leavesGlobal12_10 ++
  leavesGlobal12_11 ++
  leavesGlobal12_12 ++
  leavesGlobal12_13 ++
  leavesGlobal12_14 ++
  leavesGlobal12_15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie12 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 12 8192) (.leaf 4108 8192)) (.leaf 2060 4096)) (.node (.leaf 1036 4096) (.leaf 3084 4096))) (.node (.leaf 524 2048) (.node (.leaf 1548 4096) (.leaf 3596 4096)))) (.node (.node (.node (.leaf 268 4096) (.node (.leaf 2316 8192) (.leaf 6412 8192))) (.node (.leaf 1292 4096) (.leaf 3340 4096))) (.leaf 780 1024))) (.node (.node (.node (.node (.node (.leaf 140 8192) (.node (.leaf 4236 16384) (.leaf 12428 16384))) (.node (.node (.leaf 2188 16384) (.node (.leaf 10380 32768) (.leaf 26764 32768))) (.node (.leaf 6284 16384) (.leaf 14476 16384)))) (.node (.node (.node (.node (.leaf 1164 32768) (.leaf 17548 32768)) (.node (.node (.leaf 9356 65536) (.leaf 42124 65536)) (.leaf 25740 32768))) (.node (.leaf 5260 16384) (.leaf 13452 16384))) (.node (.leaf 3212 8192) (.leaf 7308 8192)))) (.node (.node (.node (.node (.leaf 652 16384) (.leaf 8844 16384)) (.node (.leaf 4748 16384) (.leaf 12940 16384))) (.node (.node (.node (.leaf 2700 32768) (.leaf 19084 32768)) (.node (.leaf 10892 32768) (.leaf 27276 32768))) (.node (.node (.leaf 6796 32768) (.node (.leaf 23180 65536) (.node (.leaf 55948 131072) (.node (.leaf 121484 262144) (.leaf 252556 262144))))) (.node (.leaf 14988 32768) (.node (.leaf 31372 65536) (.leaf 64140 65536)))))) (.node (.node (.node (.node (.leaf 1676 32768) (.node (.node (.leaf 18060 131072) (.leaf 83596 131072)) (.node (.node (.leaf 50828 262144) (.leaf 181900 262144)) (.node (.leaf 116364 262144) (.leaf 247436 262144))))) (.node (.node (.node (.leaf 9868 131072) (.leaf 75404 131072)) (.leaf 42636 65536)) (.leaf 26252 32768))) (.node (.node (.leaf 5772 32768) (.leaf 22156 32768)) (.node (.leaf 13964 32768) (.node (.node (.leaf 30348 131072) (.leaf 95884 131072)) (.node (.leaf 63116 131072) (.leaf 128652 131072)))))) (.node (.leaf 3724 8192) (.node (.leaf 7820 16384) (.node (.leaf 16012 32768) (.node (.leaf 32396 65536) (.leaf 65164 65536)))))))) (.node (.node (.node (.leaf 396 4096) (.leaf 2444 4096)) (.node (.node (.node (.leaf 1420 16384) (.leaf 9612 16384)) (.leaf 5516 8192)) (.node (.node (.leaf 3468 16384) (.leaf 11660 16384)) (.leaf 7564 8192)))) (.node (.node (.leaf 908 4096) (.node (.node (.leaf 2956 16384) (.node (.leaf 11148 32768) (.leaf 27532 32768))) (.node (.leaf 7052 16384) (.leaf 15244 16384)))) (.node (.node (.leaf 1932 8192) (.leaf 6028 8192)) (.node (.node (.leaf 3980 16384) (.node (.leaf 12172 32768) (.node (.leaf 28556 65536) (.node (.leaf 61324 131072) (.leaf 126860 131072))))) (.leaf 8076 8192))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 76 131072) (.leaf 65612 131072)) (.leaf 32844 65536)) (.leaf 16460 32768)) (.node (.node (.node (.leaf 8268 131072) (.leaf 73804 131072)) (.node (.leaf 41036 131072) (.leaf 106572 131072))) (.leaf 24652 32768))) (.node (.node (.leaf 4172 32768) (.node (.node (.node (.leaf 20556 262144) (.leaf 151628 262144)) (.leaf 86092 131072)) (.node (.leaf 53324 131072) (.leaf 118860 131072)))) (.node (.node (.leaf 12364 65536) (.leaf 45132 65536)) (.node (.node (.node (.node (.leaf 28748 524288) (.leaf 290892 524288)) (.leaf 159820 262144)) (.leaf 94284 131072)) (.leaf 61516 65536))))) (.node (.node (.node (.node (.leaf 2124 65536) (.node (.leaf 34892 131072) (.node (.leaf 100428 262144) (.leaf 231500 262144)))) (.node (.leaf 18508 65536) (.node (.node (.node (.leaf 51276 524288) (.leaf 313420 524288)) (.leaf 182348 262144)) (.leaf 116812 131072)))) (.node (.leaf 10316 32768) (.node (.node (.node (.leaf 26700 262144) (.node (.node (.leaf 157772 1048576) (.leaf 682060 1048576)) (.node (.leaf 419916 1048576) (.leaf 944204 1048576)))) (.leaf 92236 131072)) (.node (.node (.node (.node (.leaf 59468 1048576) (.node (.leaf 583756 2097152) (.leaf 1632332 2097152))) (.node (.leaf 321612 1048576) (.node (.leaf 845900 2097152) (.leaf 1894476 2097152)))) (.leaf 190540 262144)) (.node (.node (.node (.leaf 125004 1048576) (.node (.node (.node (.node (.leaf 649292 16777216) (.leaf 9037900 16777216)) (.leaf 4843596 8388608)) (.leaf 2746444 4194304)) (.leaf 1697868 2097152))) (.leaf 387148 524288)) (.node (.leaf 256076 524288) (.leaf 518220 524288))))))) (.node (.node (.node (.leaf 6220 65536) (.node (.node (.leaf 38988 262144) (.leaf 170060 262144)) (.leaf 104524 131072))) (.leaf 22604 32768)) (.leaf 14412 16384)))) (.node (.node (.node (.node (.node (.node (.leaf 1100 131072) (.node (.leaf 66636 262144) (.node (.leaf 197708 524288) (.node (.leaf 459852 1048576) (.leaf 984140 1048576))))) (.leaf 33868 65536)) (.node (.leaf 17484 65536) (.node (.leaf 50252 131072) (.leaf 115788 131072)))) (.node (.node (.node (.leaf 9292 131072) (.leaf 74828 131072)) (.leaf 42060 65536)) (.leaf 25676 32768))) (.node (.node (.node (.leaf 5196 65536) (.leaf 37964 65536)) (.leaf 21580 32768)) (.leaf 13388 16384))) (.node (.node (.node (.leaf 3148 32768) (.node (.leaf 19532 65536) (.node (.node (.leaf 52300 262144) (.leaf 183372 262144)) (.leaf 117836 131072)))) (.node (.node (.node (.leaf 11340 131072) (.leaf 76876 131072)) (.node (.node (.leaf 44108 262144) (.node (.leaf 175180 524288) (.node (.leaf 437324 1048576) (.leaf 961612 1048576)))) (.node (.leaf 109644 262144) (.leaf 240716 262144)))) (.node (.node (.leaf 27724 131072) (.leaf 93260 131072)) (.node (.leaf 60492 131072) (.leaf 126028 131072))))) (.node (.node (.node (.node (.leaf 7244 131072) (.node (.leaf 72780 262144) (.leaf 203852 262144))) (.leaf 40012 65536)) (.node (.leaf 23628 65536) (.node (.node (.leaf 56396 262144) (.leaf 187468 262144)) (.leaf 121932 131072)))) (.leaf 15436 16384))))) (.node (.node (.node (.leaf 588 8192) (.node (.node (.node (.node (.leaf 4684 131072) (.leaf 70220 131072)) (.leaf 37452 65536)) (.leaf 21068 32768)) (.node (.leaf 12876 32768) (.leaf 29260 32768)))) (.node (.node (.node (.node (.node (.leaf 2636 131072) (.leaf 68172 131072)) (.leaf 35404 65536)) (.leaf 19020 32768)) (.leaf 10828 16384)) (.node (.node (.node (.node (.leaf 6732 131072) (.leaf 72268 131072)) (.leaf 39500 65536)) (.leaf 23116 32768)) (.node (.node (.leaf 14924 65536) (.leaf 47692 65536)) (.node (.leaf 31308 65536) (.leaf 64076 65536)))))) (.node (.node (.node (.node (.leaf 1612 32768) (.leaf 17996 32768)) (.leaf 9804 16384)) (.leaf 5708 8192)) (.node (.node (.node (.node (.leaf 3660 65536) (.node (.leaf 36428 131072) (.node (.leaf 101964 262144) (.leaf 233036 262144)))) (.leaf 20044 32768)) (.leaf 11852 16384)) (.node (.leaf 7756 16384) (.node (.leaf 15948 32768) (.node (.leaf 32332 65536) (.node (.leaf 65100 131072) (.leaf 130636 131072))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 332 65536) (.leaf 33100 65536)) (.node (.node (.node (.leaf 16716 262144) (.leaf 147788 262144)) (.node (.leaf 82252 262144) (.leaf 213324 262144))) (.leaf 49484 65536))) (.leaf 8524 16384)) (.leaf 4428 8192)) (.node (.node (.node (.leaf 2380 32768) (.leaf 18764 32768)) (.leaf 10572 16384)) (.node (.node (.node (.node (.node (.node (.node (.leaf 6476 1048576) (.node (.leaf 530764 2097152) (.leaf 1579340 2097152))) (.leaf 268620 524288)) (.node (.leaf 137548 524288) (.leaf 399692 524288))) (.leaf 72012 131072)) (.leaf 39244 65536)) (.node (.leaf 22860 65536) (.node (.node (.leaf 55628 262144) (.leaf 186700 262144)) (.node (.node (.node (.leaf 121164 1048576) (.leaf 645452 1048576)) (.leaf 383308 524288)) (.leaf 252236 262144))))) (.leaf 14668 16384)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1356 262144) (.leaf 132428 262144)) (.leaf 66892 131072)) (.leaf 34124 65536)) (.node (.leaf 17740 65536) (.leaf 50508 65536))) (.leaf 9548 16384)) (.node (.node (.node (.node (.node (.leaf 5452 262144) (.leaf 136524 262144)) (.leaf 70988 131072)) (.leaf 38220 65536)) (.node (.leaf 21836 65536) (.node (.node (.leaf 54604 262144) (.leaf 185676 262144)) (.node (.leaf 120140 262144) (.leaf 251212 262144))))) (.node (.leaf 13644 32768) (.node (.node (.leaf 30028 131072) (.node (.leaf 95564 262144) (.leaf 226636 262144))) (.node (.leaf 62796 131072) (.leaf 128332 131072)))))) (.node (.node (.node (.leaf 3404 32768) (.node (.leaf 19788 65536) (.node (.leaf 52556 131072) (.leaf 118092 131072)))) (.node (.leaf 11596 32768) (.node (.leaf 27980 65536) (.node (.leaf 60748 131072) (.leaf 126284 131072))))) (.node (.node (.node (.leaf 7500 65536) (.leaf 40268 65536)) (.leaf 23884 32768)) (.node (.node (.node (.leaf 15692 131072) (.leaf 81228 131072)) (.leaf 48460 65536)) (.node (.leaf 32076 65536) (.leaf 64844 65536))))))) (.node (.node (.node (.node (.leaf 844 16384) (.node (.node (.node (.leaf 9036 131072) (.leaf 74572 131072)) (.leaf 41804 65536)) (.leaf 25420 32768))) (.node (.leaf 4940 16384) (.node (.leaf 13132 32768) (.leaf 29516 32768)))) (.node (.node (.leaf 2892 16384) (.leaf 11084 16384)) (.node (.node (.node (.node (.node (.leaf 6988 262144) (.node (.leaf 138060 524288) (.leaf 400204 524288))) (.leaf 72524 131072)) (.node (.node (.leaf 39756 262144) (.leaf 170828 262144)) (.node (.leaf 105292 262144) (.leaf 236364 262144)))) (.node (.leaf 23372 65536) (.leaf 56140 65536))) (.node (.node (.leaf 15180 65536) (.node (.leaf 47948 131072) (.node (.leaf 113484 262144) (.leaf 244556 262144)))) (.leaf 31564 32768))))) (.node (.node (.node (.node (.leaf 1868 32768) (.leaf 18252 32768)) (.node (.node (.leaf 10060 65536) (.leaf 42828 65536)) (.leaf 26444 32768))) (.leaf 5964 8192)) (.node (.node (.node (.node (.leaf 3916 65536) (.node (.leaf 36684 131072) (.node (.leaf 102220 262144) (.leaf 233292 262144)))) (.node (.node (.leaf 20300 131072) (.leaf 85836 131072)) (.leaf 53068 65536))) (.leaf 12108 16384)) (.node (.node (.node (.leaf 8012 65536) (.node (.leaf 40780 131072) (.leaf 106316 131072))) (.node (.leaf 24396 65536) (.leaf 57164 65536))) (.node (.node (.node (.node (.leaf 16204 262144) (.leaf 147276 262144)) (.node (.node (.leaf 81740 524288) (.leaf 343884 524288)) (.node (.leaf 212812 524288) (.leaf 474956 524288)))) (.leaf 48972 65536)) (.leaf 32588 32768)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 204 65536) (.node (.leaf 32972 131072) (.leaf 98508 131072))) (.node (.leaf 16588 65536) (.leaf 49356 65536))) (.leaf 8396 16384)) (.node (.node (.leaf 4300 32768) (.node (.leaf 20684 65536) (.leaf 53452 65536))) (.node (.leaf 12492 32768) (.leaf 28876 32768)))) (.node (.node (.node (.leaf 2252 32768) (.node (.leaf 18636 65536) (.node (.leaf 51404 131072) (.leaf 116940 131072)))) (.node (.node (.leaf 10444 65536) (.node (.leaf 43212 131072) (.leaf 108748 131072))) (.leaf 26828 32768))) (.leaf 6348 8192))) (.node (.node (.node (.node (.leaf 1228 32768) (.leaf 17612 32768)) (.leaf 9420 16384)) (.node (.leaf 5324 16384) (.leaf 13516 16384))) (.node (.leaf 3276 8192) (.node (.leaf 7372 16384) (.node (.leaf 15564 32768) (.leaf 31948 32768)))))) (.node (.node (.node (.leaf 716 8192) (.leaf 4812 8192)) (.leaf 2764 4096)) (.node (.node (.node (.node (.leaf 1740 32768) (.leaf 18124 32768)) (.node (.node (.leaf 9932 65536) (.leaf 42700 65536)) (.leaf 26316 32768))) (.node (.leaf 5836 16384) (.leaf 14028 16384))) (.node (.node (.leaf 3788 16384) (.node (.leaf 11980 32768) (.leaf 28364 32768))) (.leaf 7884 8192))))) (.node (.node (.node (.node (.node (.leaf 460 16384) (.node (.node (.leaf 8652 65536) (.leaf 41420 65536)) (.leaf 25036 32768))) (.node (.leaf 4556 16384) (.node (.node (.node (.leaf 12748 131072) (.leaf 78284 131072)) (.node (.leaf 45516 131072) (.leaf 111052 131072))) (.leaf 29132 32768)))) (.node (.node (.node (.leaf 2508 32768) (.node (.leaf 18892 65536) (.leaf 51660 65536))) (.node (.leaf 10700 32768) (.node (.leaf 27084 65536) (.node (.leaf 59852 131072) (.leaf 125388 131072))))) (.node (.node (.node (.leaf 6604 65536) (.leaf 39372 65536)) (.node (.node (.node (.leaf 22988 262144) (.leaf 154060 262144)) (.leaf 88524 131072)) (.node (.leaf 55756 131072) (.leaf 121292 131072)))) (.leaf 14796 16384)))) (.node (.node (.node (.leaf 1484 16384) (.node (.leaf 9676 32768) (.node (.leaf 26060 65536) (.leaf 58828 65536)))) (.node (.node (.leaf 5580 32768) (.node (.node (.leaf 21964 131072) (.node (.node (.leaf 87500 524288) (.node (.node (.leaf 349644 2097152) (.leaf 1398220 2097152)) (.leaf 873932 1048576))) (.node (.leaf 218572 524288) (.leaf 480716 524288)))) (.node (.node (.node (.leaf 54732 524288) (.node (.node (.leaf 316876 2097152) (.leaf 1365452 2097152)) (.leaf 841164 1048576))) (.leaf 185804 262144)) (.node (.leaf 120268 262144) (.node (.node (.node (.leaf 251340 2097152) (.leaf 1299916 2097152)) (.leaf 775628 1048576)) (.leaf 513484 524288)))))) (.leaf 13772 16384))) (.node (.leaf 3532 8192) (.node (.node (.node (.node (.leaf 7628 131072) (.leaf 73164 131072)) (.node (.node (.node (.node (.leaf 40396 1048576) (.node (.leaf 564684 2097152) (.node (.leaf 1613260 4194304) (.leaf 3710412 4194304)))) (.leaf 302540 524288)) (.node (.leaf 171468 524288) (.leaf 433612 524288))) (.leaf 105932 131072))) (.node (.leaf 24012 65536) (.leaf 56780 65536))) (.node (.leaf 15820 32768) (.node (.node (.node (.leaf 32204 262144) (.leaf 163276 262144)) (.leaf 97740 131072)) (.node (.node (.leaf 64972 262144) (.leaf 196044 262144)) (.node (.node (.leaf 130508 524288) (.node (.leaf 392652 1048576) (.node (.leaf 916940 2097152) (.leaf 1965516 2097152)))) (.leaf 261580 262144))))))))) (.node (.node (.node (.node (.node (.node (.leaf 972 65536) (.leaf 33740 65536)) (.node (.leaf 17356 65536) (.node (.leaf 50124 131072) (.leaf 115660 131072)))) (.node (.node (.leaf 9164 65536) (.leaf 41932 65536)) (.leaf 25548 32768))) (.node (.node (.node (.leaf 5068 65536) (.node (.node (.node (.leaf 37836 524288) (.leaf 299980 524288)) (.leaf 168908 262144)) (.leaf 103372 131072))) (.leaf 21452 32768)) (.node (.node (.node (.leaf 13260 131072) (.leaf 78796 131072)) (.leaf 46028 65536)) (.node (.node (.leaf 29644 131072) (.leaf 95180 131072)) (.leaf 62412 65536))))) (.node (.node (.node (.leaf 3020 32768) (.leaf 19404 32768)) (.node (.node (.node (.leaf 11212 131072) (.leaf 76748 131072)) (.leaf 43980 65536)) (.leaf 27596 32768))) (.node (.node (.leaf 7116 32768) (.leaf 23500 32768)) (.node (.node (.leaf 15308 65536) (.leaf 48076 65536)) (.node (.node (.leaf 31692 131072) (.leaf 97228 131072)) (.node (.node (.leaf 64460 262144) (.leaf 195532 262144)) (.leaf 129996 131072))))))) (.node (.node (.node (.leaf 1996 16384) (.leaf 10188 16384)) (.node (.node (.leaf 6092 32768) (.leaf 22476 32768)) (.leaf 14284 16384))) (.node (.node (.leaf 4044 16384) (.node (.node (.leaf 12236 65536) (.leaf 45004 65536)) (.leaf 28620 32768))) (.leaf 8140 8192)))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 44 32768) (.leaf 16428 32768)) (.node (.node (.node (.node (.leaf 8236 262144) (.node (.leaf 139308 524288) (.node (.leaf 401452 1048576) (.leaf 925740 1048576)))) (.node (.leaf 73772 262144) (.leaf 204844 262144))) (.node (.leaf 41004 131072) (.leaf 106540 131072))) (.leaf 24620 32768))) (.leaf 4140 8192)) (.leaf 2092 4096)) (.node (.leaf 1068 4096) (.leaf 3116 4096))) (.node (.node (.node (.leaf 556 8192) (.node (.leaf 4652 16384) (.node (.leaf 12844 32768) (.leaf 29228 32768)))) (.leaf 2604 4096)) (.leaf 1580 2048))) (.node (.node (.node (.node (.node (.leaf 300 16384) (.node (.leaf 8492 32768) (.node (.node (.node (.node (.leaf 24876 524288) (.leaf 287020 524288)) (.leaf 155948 262144)) (.node (.leaf 90412 262144) (.leaf 221484 262144))) (.leaf 57644 65536)))) (.node (.leaf 4396 16384) (.node (.node (.node (.leaf 12588 131072) (.node (.node (.leaf 78124 524288) (.leaf 340268 524288)) (.leaf 209196 262144))) (.node (.node (.node (.leaf 45356 524288) (.leaf 307500 524288)) (.leaf 176428 262144)) (.node (.node (.leaf 110892 524288) (.node (.node (.node (.leaf 373036 4194304) (.leaf 2470188 4194304)) (.leaf 1421612 2097152)) (.leaf 897324 1048576))) (.node (.node (.leaf 241964 1048576) (.node (.leaf 766252 2097152) (.leaf 1814828 2097152))) (.leaf 504108 524288))))) (.leaf 28972 32768)))) (.node (.node (.leaf 2348 16384) (.leaf 10540 16384)) (.node (.node (.leaf 6444 32768) (.node (.leaf 22828 65536) (.leaf 55596 65536))) (.node (.leaf 14636 32768) (.leaf 31020 32768))))) (.node (.node (.node (.node (.node (.leaf 1324 65536) (.node (.leaf 34092 131072) (.leaf 99628 131072))) (.node (.leaf 17708 65536) (.leaf 50476 65536))) (.node (.node (.node (.node (.leaf 9516 262144) (.node (.leaf 140588 524288) (.leaf 402732 524288))) (.node (.node (.leaf 75052 524288) (.leaf 337196 524288)) (.leaf 206124 262144))) (.node (.leaf 42284 131072) (.node (.leaf 107820 262144) (.leaf 238892 262144)))) (.node (.node (.node (.node (.node (.leaf 25900 1048576) (.node (.leaf 550188 2097152) (.leaf 1598764 2097152))) (.leaf 288044 524288)) (.leaf 156972 262144)) (.leaf 91436 131072)) (.leaf 58668 65536)))) (.leaf 5420 8192)) (.node (.node (.node (.leaf 3372 32768) (.leaf 19756 32768)) (.node (.node (.leaf 11564 65536) (.leaf 44332 65536)) (.node (.leaf 27948 65536) (.node (.leaf 60716 131072) (.leaf 126252 131072))))) (.node (.node (.node (.node (.leaf 7468 131072) (.node (.leaf 73004 262144) (.leaf 204076 262144))) (.node (.node (.leaf 40236 262144) (.leaf 171308 262144)) (.leaf 105772 131072))) (.node (.leaf 23852 65536) (.node (.leaf 56620 131072) (.leaf 122156 131072)))) (.node (.leaf 15660 32768) (.leaf 32044 32768)))))) (.node (.node (.node (.node (.leaf 812 16384) (.leaf 9004 16384)) (.node (.leaf 4908 16384) (.leaf 13100 16384))) (.leaf 2860 4096)) (.node (.node (.leaf 1836 8192) (.leaf 5932 8192)) (.node (.leaf 3884 8192) (.node (.leaf 7980 16384) (.leaf 16172 16384))))))) (.node (.node (.leaf 172 1024) (.node (.node (.leaf 684 4096) (.leaf 2732 4096)) (.node (.node (.leaf 1708 8192) (.leaf 5804 8192)) (.leaf 3756 4096)))) (.node (.leaf 428 1024) (.node (.node (.node (.node (.leaf 940 16384) (.node (.leaf 9132 32768) (.leaf 25516 32768))) (.leaf 5036 8192)) (.node (.node (.node (.leaf 2988 32768) (.leaf 19372 32768)) (.leaf 11180 16384)) (.node (.leaf 7084 16384) (.node (.leaf 15276 32768) (.leaf 31660 32768))))) (.node (.node (.node (.leaf 1964 16384) (.leaf 10156 16384)) (.node (.node (.leaf 6060 32768) (.leaf 22444 32768)) (.node (.leaf 14252 32768) (.leaf 30636 32768)))) (.node (.leaf 4012 8192) (.node (.node (.node (.node (.node (.leaf 8108 262144) (.leaf 139180 262144)) (.node (.leaf 73644 262144) (.leaf 204716 262144))) (.leaf 40876 65536)) (.node (.node (.node (.leaf 24492 262144) (.leaf 155564 262144)) (.leaf 90028 131072)) (.leaf 57260 65536))) (.leaf 16300 16384)))))))) (.node (.node (.node (.node (.node (.leaf 108 4096) (.leaf 2156 4096)) (.node (.node (.leaf 1132 8192) (.node (.node (.node (.leaf 5228 65536) (.leaf 37996 65536)) (.node (.leaf 21612 65536) (.leaf 54380 65536))) (.node (.leaf 13420 32768) (.leaf 29804 32768)))) (.leaf 3180 4096))) (.node (.node (.leaf 620 4096) (.leaf 2668 4096)) (.node (.node (.node (.node (.node (.node (.leaf 1644 131072) (.leaf 67180 131072)) (.leaf 34412 65536)) (.node (.leaf 18028 65536) (.leaf 50796 65536))) (.leaf 9836 16384)) (.node (.node (.leaf 5740 32768) (.node (.leaf 22124 65536) (.node (.node (.leaf 54892 262144) (.node (.leaf 185964 524288) (.leaf 448108 524288))) (.leaf 120428 131072)))) (.node (.node (.leaf 13932 65536) (.leaf 46700 65536)) (.node (.leaf 30316 65536) (.leaf 63084 65536))))) (.node (.node (.leaf 3692 16384) (.node (.node (.leaf 11884 65536) (.leaf 44652 65536)) (.node (.leaf 28268 65536) (.node (.node (.leaf 61036 262144) (.leaf 192108 262144)) (.leaf 126572 131072))))) (.node (.node (.node (.node (.leaf 7788 131072) (.leaf 73324 131072)) (.leaf 40556 65536)) (.leaf 24172 32768)) (.node (.leaf 15980 32768) (.leaf 32364 32768))))))) (.node (.leaf 364 1024) (.node (.leaf 876 2048) (.leaf 1900 2048)))) (.node (.node (.node (.node (.node (.leaf 236 8192) (.node (.leaf 4332 16384) (.leaf 12524 16384))) (.node (.node (.leaf 2284 16384) (.leaf 10476 16384)) (.leaf 6380 8192))) (.node (.node (.leaf 1260 8192) (.node (.leaf 5356 16384) (.node (.node (.leaf 13548 65536) (.leaf 46316 65536)) (.node (.leaf 29932 65536) (.leaf 62700 65536))))) (.leaf 3308 4096))) (.node (.node (.node (.leaf 748 8192) (.leaf 4844 8192)) (.leaf 2796 4096)) (.node (.leaf 1772 4096) (.leaf 3820 4096)))) (.node (.node (.node (.leaf 492 4096) (.leaf 2540 4096)) (.leaf 1516 2048)) (.node (.node (.node (.node (.leaf 1004 16384) (.node (.leaf 9196 32768) (.leaf 25580 32768))) (.node (.node (.node (.leaf 5100 65536) (.leaf 37868 65536)) (.leaf 21484 32768)) (.leaf 13292 16384))) (.leaf 3052 4096)) (.leaf 2028 2048)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check12 : coverTrie12.check 12 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie12_cylinders :
    coverTrie12.cylinders =
      leavesGroup12.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup12_shape :
    (leavesGroup12.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup12, leavesGlobal12_01, leavesGlobal12_02, leavesGlobal12_03, leavesGlobal12_04, leavesGlobal12_05, leavesGlobal12_06, leavesGlobal12_07, leavesGlobal12_08, leavesGlobal12_09, leavesGlobal12_10, leavesGlobal12_11, leavesGlobal12_12, leavesGlobal12_13, leavesGlobal12_14, leavesGlobal12_15, List.all_append,
    leavesGlobal_shape_of leavesChunk12_01_shape.2 table12_01_shape,
    leavesGlobal_shape_of leavesChunk12_02_shape.2 table12_02_shape,
    leavesGlobal_shape_of leavesChunk12_03_shape.2 table12_03_shape,
    leavesGlobal_shape_of leavesChunk12_04_shape.2 table12_04_shape,
    leavesGlobal_shape_of leavesChunk12_05_shape.2 table12_05_shape,
    leavesGlobal_shape_of leavesChunk12_06_shape.2 table12_06_shape,
    leavesGlobal_shape_of leavesChunk12_07_shape.2 table12_07_shape,
    leavesGlobal_shape_of leavesChunk12_08_shape.2 table12_08_shape,
    leavesGlobal_shape_of leavesChunk12_09_shape.2 table12_09_shape,
    leavesGlobal_shape_of leavesChunk12_10_shape.2 table12_10_shape,
    leavesGlobal_shape_of leavesChunk12_11_shape.2 table12_11_shape,
    leavesGlobal_shape_of leavesChunk12_12_shape.2 table12_12_shape,
    leavesGlobal_shape_of leavesChunk12_13_shape.2 table12_13_shape,
    leavesGlobal_shape_of leavesChunk12_14_shape.2 table12_14_shape,
    leavesGlobal_shape_of leavesChunk12_15_shape.2 table12_15_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global12 :
    (leavesGroup12.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup12, List.all_append,
    leavesGlobal12_01_all endsAt endsAt_natAbs table12_01_endsAt,
    leavesGlobal12_02_all endsAt endsAt_natAbs table12_02_endsAt,
    leavesGlobal12_03_all endsAt endsAt_natAbs table12_03_endsAt,
    leavesGlobal12_04_all endsAt endsAt_natAbs table12_04_endsAt,
    leavesGlobal12_05_all endsAt endsAt_natAbs table12_05_endsAt,
    leavesGlobal12_06_all endsAt endsAt_natAbs table12_06_endsAt,
    leavesGlobal12_07_all endsAt endsAt_natAbs table12_07_endsAt,
    leavesGlobal12_08_all endsAt endsAt_natAbs table12_08_endsAt,
    leavesGlobal12_09_all endsAt endsAt_natAbs table12_09_endsAt,
    leavesGlobal12_10_all endsAt endsAt_natAbs table12_10_endsAt,
    leavesGlobal12_11_all endsAt endsAt_natAbs table12_11_endsAt,
    leavesGlobal12_12_all endsAt endsAt_natAbs table12_12_endsAt,
    leavesGlobal12_13_all endsAt endsAt_natAbs table12_13_endsAt,
    leavesGlobal12_14_all endsAt endsAt_natAbs table12_14_endsAt,
    leavesGlobal12_15_all endsAt endsAt_natAbs table12_15_endsAt, Bool.and_self]

theorem path_all_group12 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 12) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie12) (r := 12)
      (d := 5) (z := z) trie_check12 hz
  rw [coverTrie12_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup12_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global12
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

#print axioms trie_check12
#print axioms coverTrie12_cylinders
#print axioms leavesGroup12_shape
#print axioms all_leaves_global12
#print axioms path_all_group12

end R329Forest
