/- R329 forest cover group 2 (z % 32 = 2):
   698 leaves in 14 chunks, dyadic CoverTrie
   (r, 2^depth) with linear cylinders equality, per-chunk
   endpoint-table discharge.  No callback discharged alone. -/
import Collatz.Community.Ledger.R329Group02Part1
import Collatz.Community.Ledger.R329Group02Part2
import Collatz.Community.Ledger.R329Group02Part3
import Collatz.Community.Ledger.R329Group02Part4
import Collatz.Community.Ledger.R329HelperIndex
import Collatz.Community.Ledger.R329CoverTrieCore

namespace R329Forest

def leavesGroup02 : List (Nat × Nat × List Int) :=
  leavesGlobal02_01 ++
  leavesGlobal02_02 ++
  leavesGlobal02_03 ++
  leavesGlobal02_04 ++
  leavesGlobal02_05 ++
  leavesGlobal02_06 ++
  leavesGlobal02_07 ++
  leavesGlobal02_08 ++
  leavesGlobal02_09 ++
  leavesGlobal02_10 ++
  leavesGlobal02_11 ++
  leavesGlobal02_12 ++
  leavesGlobal02_13 ++
  leavesGlobal02_14

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
def coverTrie02 : CoverTrie :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 2 16384) (.node (.node (.leaf 8194 65536) (.leaf 40962 65536)) (.leaf 24578 32768))) (.node (.node (.leaf 4098 32768) (.leaf 20482 32768)) (.leaf 12290 16384))) (.node (.node (.node (.leaf 2050 32768) (.leaf 18434 32768)) (.node (.node (.leaf 10242 65536) (.leaf 43010 65536)) (.leaf 26626 32768))) (.node (.node (.leaf 6146 32768) (.node (.leaf 22530 65536) (.leaf 55298 65536))) (.leaf 14338 16384)))) (.node (.node (.node (.node (.leaf 1026 32768) (.leaf 17410 32768)) (.node (.leaf 9218 32768) (.leaf 25602 32768))) (.node (.leaf 5122 16384) (.leaf 13314 16384))) (.node (.node (.node (.leaf 3074 32768) (.node (.leaf 19458 65536) (.leaf 52226 65536))) (.node (.leaf 11266 32768) (.leaf 27650 32768))) (.node (.leaf 7170 16384) (.leaf 15362 16384))))) (.node (.node (.node (.node (.leaf 514 16384) (.node (.leaf 8706 32768) (.leaf 25090 32768))) (.leaf 4610 8192)) (.node (.node (.leaf 2562 16384) (.leaf 10754 16384)) (.node (.node (.leaf 6658 32768) (.leaf 23042 32768)) (.node (.leaf 14850 32768) (.leaf 31234 32768))))) (.node (.node (.node (.node (.leaf 1538 32768) (.node (.leaf 17922 65536) (.leaf 50690 65536))) (.node (.leaf 9730 32768) (.node (.leaf 26114 65536) (.leaf 58882 65536)))) (.node (.leaf 5634 16384) (.node (.node (.leaf 13826 65536) (.leaf 46594 65536)) (.node (.leaf 30210 65536) (.leaf 62978 65536))))) (.node (.leaf 3586 8192) (.node (.leaf 7682 16384) (.leaf 15874 16384)))))) (.node (.node (.node (.node (.node (.leaf 258 16384) (.leaf 8450 16384)) (.leaf 4354 8192)) (.node (.leaf 2306 8192) (.node (.leaf 6402 16384) (.node (.node (.leaf 14594 65536) (.leaf 47362 65536)) (.node (.node (.node (.node (.leaf 30978 524288) (.leaf 293122 524288)) (.node (.leaf 162050 524288) (.leaf 424194 524288))) (.leaf 96514 131072)) (.node (.node (.leaf 63746 262144) (.leaf 194818 262144)) (.leaf 129282 131072))))))) (.node (.node (.node (.node (.node (.leaf 1282 65536) (.node (.leaf 34050 131072) (.node (.leaf 99586 262144) (.node (.leaf 230658 524288) (.leaf 492802 524288))))) (.node (.leaf 17666 65536) (.leaf 50434 65536))) (.node (.node (.leaf 9474 65536) (.leaf 42242 65536)) (.leaf 25858 32768))) (.leaf 5378 8192)) (.node (.node (.leaf 3330 16384) (.leaf 11522 16384)) (.node (.leaf 7426 16384) (.leaf 15618 16384))))) (.node (.node (.leaf 770 4096) (.node (.node (.node (.node (.node (.leaf 2818 131072) (.leaf 68354 131072)) (.node (.node (.leaf 35586 262144) (.leaf 166658 262144)) (.leaf 101122 131072))) (.node (.node (.leaf 19202 131072) (.leaf 84738 131072)) (.node (.leaf 51970 131072) (.leaf 117506 131072)))) (.node (.node (.leaf 11010 65536) (.node (.leaf 43778 131072) (.leaf 109314 131072))) (.leaf 27394 32768))) (.leaf 6914 8192))) (.node (.node (.leaf 1794 8192) (.leaf 5890 8192)) (.leaf 3842 4096))))) (.node (.node (.node (.node (.node (.leaf 130 8192) (.node (.leaf 4226 16384) (.leaf 12418 16384))) (.node (.node (.leaf 2178 16384) (.node (.leaf 10370 32768) (.leaf 26754 32768))) (.leaf 6274 8192))) (.leaf 1154 2048)) (.node (.leaf 642 2048) (.node (.node (.leaf 1666 8192) (.leaf 5762 8192)) (.node (.node (.node (.leaf 3714 32768) (.leaf 20098 32768)) (.node (.leaf 11906 32768) (.node (.leaf 28290 65536) (.leaf 61058 65536)))) (.node (.leaf 7810 16384) (.leaf 16002 16384)))))) (.node (.node (.node (.node (.node (.node (.leaf 386 32768) (.leaf 16770 32768)) (.leaf 8578 16384)) (.leaf 4482 8192)) (.node (.node (.node (.node (.node (.node (.node (.leaf 2434 524288) (.leaf 264578 524288)) (.node (.leaf 133506 524288) (.node (.leaf 395650 1048576) (.leaf 919938 1048576)))) (.node (.leaf 67970 262144) (.leaf 199042 262144))) (.node (.leaf 35202 131072) (.leaf 100738 131072))) (.node (.leaf 18818 65536) (.leaf 51586 65536))) (.node (.node (.node (.leaf 10626 131072) (.leaf 76162 131072)) (.node (.node (.leaf 43394 262144) (.leaf 174466 262144)) (.leaf 108930 131072))) (.node (.leaf 27010 65536) (.leaf 59778 65536)))) (.leaf 6530 8192))) (.node (.node (.node (.node (.node (.leaf 1410 65536) (.leaf 34178 65536)) (.leaf 17794 32768)) (.node (.leaf 9602 32768) (.leaf 25986 32768))) (.node (.leaf 5506 16384) (.leaf 13698 16384))) (.leaf 3458 4096))) (.node (.node (.leaf 898 4096) (.node (.node (.node (.leaf 2946 32768) (.leaf 19330 32768)) (.leaf 11138 16384)) (.node (.node (.leaf 7042 32768) (.leaf 23426 32768)) (.leaf 15234 16384)))) (.node (.node (.node (.node (.node (.leaf 1922 65536) (.node (.leaf 34690 131072) (.leaf 100226 131072))) (.node (.leaf 18306 65536) (.node (.leaf 51074 131072) (.leaf 116610 131072)))) (.leaf 10114 16384)) (.node (.node (.leaf 6018 32768) (.node (.leaf 22402 65536) (.node (.node (.leaf 55170 262144) (.node (.leaf 186242 524288) (.leaf 448386 524288))) (.node (.node (.leaf 120706 524288) (.node (.node (.node (.leaf 382850 4194304) (.node (.leaf 2480002 8388608) (.leaf 6674306 8388608))) (.node (.node (.node (.node (.leaf 1431426 33554432) (.leaf 18208642 33554432)) (.leaf 9820034 16777216)) (.leaf 5625730 8388608)) (.leaf 3528578 4194304))) (.node (.leaf 907138 2097152) (.node (.leaf 1955714 4194304) (.node (.leaf 4052866 8388608) (.node (.leaf 8247170 16777216) (.leaf 16635778 16777216))))))) (.leaf 251778 262144))))) (.node (.leaf 14210 32768) (.node (.node (.leaf 30594 131072) (.leaf 96130 131072)) (.leaf 63362 65536))))) (.leaf 3970 4096)))))) (.node (.node (.node (.node (.node (.leaf 66 4096) (.node (.leaf 2114 8192) (.node (.leaf 6210 16384) (.leaf 14402 16384)))) (.node (.node (.leaf 1090 8192) (.leaf 5186 8192)) (.leaf 3138 4096))) (.node (.node (.node (.node (.leaf 578 16384) (.leaf 8770 16384)) (.node (.node (.leaf 4674 32768) (.leaf 21058 32768)) (.leaf 12866 16384))) (.node (.node (.leaf 2626 16384) (.leaf 10818 16384)) (.leaf 6722 8192))) (.leaf 1602 2048))) (.node (.node (.node (.leaf 322 4096) (.node (.node (.leaf 2370 16384) (.leaf 10562 16384)) (.node (.leaf 6466 16384) (.leaf 14658 16384)))) (.node (.leaf 1346 4096) (.node (.leaf 3394 8192) (.node (.leaf 7490 16384) (.leaf 15682 16384))))) (.node (.node (.leaf 834 4096) (.node (.node (.node (.leaf 2882 32768) (.node (.leaf 19266 65536) (.leaf 52034 65536))) (.leaf 11074 16384)) (.leaf 6978 8192))) (.node (.node (.leaf 1858 8192) (.leaf 5954 8192)) (.node (.leaf 3906 8192) (.node (.leaf 8002 16384) (.leaf 16194 16384))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 194 32768) (.node (.leaf 16578 65536) (.leaf 49346 65536))) (.node (.leaf 8386 32768) (.node (.node (.leaf 24770 131072) (.leaf 90306 131072)) (.leaf 57538 65536)))) (.node (.node (.leaf 4290 32768) (.node (.leaf 20674 65536) (.node (.leaf 53442 131072) (.leaf 118978 131072)))) (.leaf 12482 16384))) (.node (.node (.node (.node (.leaf 2242 65536) (.leaf 35010 65536)) (.node (.leaf 18626 65536) (.node (.leaf 51394 131072) (.node (.leaf 116930 262144) (.leaf 248002 262144))))) (.leaf 10434 16384)) (.node (.leaf 6338 16384) (.node (.node (.leaf 14530 65536) (.node (.node (.leaf 47298 262144) (.leaf 178370 262144)) (.leaf 112834 131072))) (.leaf 30914 32768))))) (.node (.node (.node (.node (.node (.leaf 1218 65536) (.leaf 33986 65536)) (.node (.leaf 17602 65536) (.leaf 50370 65536))) (.leaf 9410 16384)) (.node (.leaf 5314 16384) (.node (.leaf 13506 32768) (.node (.leaf 29890 65536) (.leaf 62658 65536))))) (.node (.node (.node (.node (.leaf 3266 65536) (.leaf 36034 65536)) (.leaf 19650 32768)) (.node (.leaf 11458 32768) (.leaf 27842 32768))) (.node (.node (.node (.node (.leaf 7362 131072) (.leaf 72898 131072)) (.leaf 40130 65536)) (.node (.node (.node (.leaf 23746 262144) (.leaf 154818 262144)) (.leaf 89282 131072)) (.leaf 56514 65536))) (.node (.node (.node (.leaf 15554 131072) (.leaf 81090 131072)) (.leaf 48322 65536)) (.node (.leaf 31938 65536) (.leaf 64706 65536))))))) (.node (.node (.node (.node (.node (.leaf 706 32768) (.leaf 17090 32768)) (.leaf 8898 16384)) (.leaf 4802 8192)) (.leaf 2754 4096)) (.node (.node (.leaf 1730 8192) (.node (.leaf 5826 16384) (.leaf 14018 16384))) (.node (.node (.node (.leaf 3778 32768) (.leaf 20162 32768)) (.leaf 11970 16384)) (.node (.leaf 7874 16384) (.leaf 16066 16384)))))) (.node (.node (.node (.node (.leaf 450 8192) (.node (.node (.node (.leaf 4546 65536) (.leaf 37314 65536)) (.node (.node (.node (.leaf 20930 262144) (.leaf 152002 262144)) (.leaf 86466 131072)) (.leaf 53698 65536))) (.leaf 12738 16384))) (.leaf 2498 4096)) (.node (.node (.leaf 1474 8192) (.node (.node (.node (.leaf 5570 65536) (.leaf 38338 65536)) (.node (.node (.leaf 21954 131072) (.node (.leaf 87490 262144) (.leaf 218562 262144))) (.node (.leaf 54722 131072) (.leaf 120258 131072)))) (.leaf 13762 16384))) (.node (.node (.leaf 3522 16384) (.node (.leaf 11714 32768) (.leaf 28098 32768))) (.leaf 7618 8192)))) (.node (.node (.node (.node (.node (.leaf 962 32768) (.node (.node (.leaf 17346 131072) (.leaf 82882 131072)) (.node (.node (.leaf 50114 262144) (.leaf 181186 262144)) (.leaf 115650 131072)))) (.leaf 9154 16384)) (.leaf 5058 8192)) (.node (.node (.node (.node (.leaf 3010 65536) (.leaf 35778 65536)) (.node (.node (.node (.leaf 19394 262144) (.leaf 150466 262144)) (.node (.leaf 84930 262144) (.leaf 216002 262144))) (.leaf 52162 65536))) (.node (.leaf 11202 32768) (.node (.node (.leaf 27586 131072) (.leaf 93122 131072)) (.leaf 60354 65536)))) (.node (.node (.node (.leaf 7106 65536) (.leaf 39874 65536)) (.leaf 23490 32768)) (.leaf 15298 16384)))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1986 262144) (.leaf 133058 262144)) (.leaf 67522 131072)) (.node (.leaf 34754 131072) (.node (.node (.leaf 100290 524288) (.leaf 362434 524288)) (.leaf 231362 262144)))) (.node (.node (.leaf 18370 131072) (.leaf 83906 131072)) (.node (.node (.leaf 51138 262144) (.leaf 182210 262144)) (.leaf 116674 131072)))) (.leaf 10178 16384)) (.node (.node (.leaf 6082 32768) (.node (.leaf 22466 65536) (.node (.node (.leaf 55234 262144) (.node (.leaf 186306 524288) (.leaf 448450 524288))) (.node (.leaf 120770 262144) (.leaf 251842 262144))))) (.node (.node (.leaf 14274 65536) (.leaf 47042 65536)) (.leaf 30658 32768)))) (.node (.node (.node (.leaf 4034 32768) (.leaf 20418 32768)) (.leaf 12226 16384)) (.leaf 8130 8192)))))))) (.node (.node (.node (.node (.node (.leaf 34 2048) (.leaf 1058 2048)) (.node (.leaf 546 2048) (.node (.leaf 1570 4096) (.node (.leaf 3618 8192) (.leaf 7714 8192))))) (.node (.node (.node (.node (.leaf 290 8192) (.node (.leaf 4386 16384) (.leaf 12578 16384))) (.node (.node (.node (.node (.leaf 2338 65536) (.node (.node (.leaf 35106 262144) (.leaf 166178 262144)) (.node (.node (.leaf 100642 524288) (.leaf 362786 524288)) (.leaf 231714 262144)))) (.node (.node (.leaf 18722 131072) (.leaf 84258 131072)) (.leaf 51490 65536))) (.leaf 10530 16384)) (.node (.node (.node (.leaf 6434 65536) (.leaf 39202 65536)) (.leaf 22818 32768)) (.leaf 14626 16384)))) (.node (.node (.node (.node (.leaf 1314 32768) (.leaf 17698 32768)) (.leaf 9506 16384)) (.leaf 5410 8192)) (.node (.node (.node (.node (.node (.leaf 3362 131072) (.leaf 68898 131072)) (.leaf 36130 65536)) (.node (.node (.leaf 19746 131072) (.leaf 85282 131072)) (.leaf 52514 65536))) (.leaf 11554 16384)) (.node (.leaf 7458 16384) (.node (.leaf 15650 32768) (.leaf 32034 32768)))))) (.node (.node (.node (.node (.node (.leaf 802 32768) (.leaf 17186 32768)) (.leaf 8994 16384)) (.node (.leaf 4898 16384) (.leaf 13090 16384))) (.node (.leaf 2850 8192) (.node (.node (.node (.leaf 6946 65536) (.leaf 39714 65536)) (.node (.leaf 23330 65536) (.node (.leaf 56098 131072) (.leaf 121634 131072)))) (.leaf 15138 16384)))) (.leaf 1826 2048)))) (.node (.node (.node (.node (.leaf 162 4096) (.node (.node (.leaf 2210 16384) (.node (.node (.leaf 10402 65536) (.node (.leaf 43170 131072) (.leaf 108706 131072))) (.node (.leaf 26786 65536) (.leaf 59554 65536)))) (.leaf 6306 8192))) (.node (.node (.leaf 1186 8192) (.leaf 5282 8192)) (.node (.leaf 3234 8192) (.node (.leaf 7330 16384) (.node (.leaf 15522 32768) (.node (.node (.node (.leaf 31906 262144) (.leaf 162978 262144)) (.leaf 97442 131072)) (.leaf 64674 65536))))))) (.node (.leaf 674 2048) (.node (.leaf 1698 4096) (.node (.node (.leaf 3746 16384) (.node (.leaf 11938 32768) (.node (.leaf 28322 65536) (.node (.leaf 61090 131072) (.leaf 126626 131072))))) (.node (.node (.node (.leaf 7842 65536) (.leaf 40610 65536)) (.node (.leaf 24226 65536) (.leaf 56994 65536))) (.leaf 16034 16384)))))) (.node (.leaf 418 1024) (.node (.node (.node (.leaf 930 8192) (.leaf 5026 8192)) (.node (.leaf 2978 8192) (.leaf 7074 8192))) (.node (.node (.leaf 1954 8192) (.node (.node (.node (.node (.node (.node (.node (.leaf 6050 1048576) (.leaf 530338 1048576)) (.leaf 268194 524288)) (.node (.leaf 137122 524288) (.leaf 399266 524288))) (.leaf 71586 131072)) (.node (.node (.leaf 38818 262144) (.leaf 169890 262144)) (.leaf 104354 131072))) (.node (.node (.leaf 22434 131072) (.node (.leaf 87970 262144) (.leaf 219042 262144))) (.node (.leaf 55202 131072) (.node (.leaf 120738 262144) (.leaf 251810 262144))))) (.node (.node (.node (.leaf 14242 131072) (.node (.node (.leaf 79778 524288) (.leaf 341922 524288)) (.leaf 210850 262144))) (.leaf 47010 65536)) (.node (.node (.node (.node (.leaf 30626 524288) (.leaf 292770 524288)) (.leaf 161698 262144)) (.node (.node (.node (.leaf 96162 1048576) (.node (.node (.leaf 620450 4194304) (.node (.leaf 2717602 8388608) (.leaf 6911906 8388608))) (.leaf 1669026 2097152))) (.leaf 358306 524288)) (.leaf 227234 262144))) (.node (.node (.leaf 63394 262144) (.leaf 194466 262144)) (.leaf 128930 131072)))))) (.node (.node (.leaf 4002 16384) (.node (.leaf 12194 32768) (.node (.leaf 28578 65536) (.leaf 61346 65536)))) (.node (.node (.node (.leaf 8098 65536) (.node (.leaf 40866 131072) (.node (.leaf 106402 262144) (.leaf 237474 262144)))) (.leaf 24482 32768)) (.node (.leaf 16290 32768) (.node (.leaf 32674 65536) (.leaf 65442 65536)))))))))) (.node (.node (.node (.node (.node (.node (.leaf 98 8192) (.leaf 4194 8192)) (.leaf 2146 4096)) (.leaf 1122 2048)) (.leaf 610 1024)) (.node (.node (.node (.node (.node (.node (.leaf 354 32768) (.leaf 16738 32768)) (.node (.leaf 8546 32768) (.node (.leaf 24930 65536) (.node (.leaf 57698 131072) (.node (.node (.leaf 123234 524288) (.leaf 385378 524288)) (.leaf 254306 262144)))))) (.leaf 4450 8192)) (.node (.node (.node (.node (.leaf 2402 65536) (.leaf 35170 65536)) (.leaf 18786 32768)) (.leaf 10594 16384)) (.node (.leaf 6498 16384) (.node (.leaf 14690 32768) (.leaf 31074 32768))))) (.node (.node (.node (.node (.leaf 1378 32768) (.node (.node (.leaf 17762 131072) (.node (.leaf 83298 262144) (.leaf 214370 262144))) (.node (.node (.node (.leaf 50530 524288) (.leaf 312674 524288)) (.leaf 181602 262144)) (.leaf 116066 131072)))) (.node (.leaf 9570 32768) (.node (.node (.leaf 25954 131072) (.node (.leaf 91490 262144) (.leaf 222562 262144))) (.leaf 58722 65536)))) (.node (.node (.node (.leaf 5474 65536) (.node (.node (.leaf 38242 262144) (.leaf 169314 262144)) (.leaf 103778 131072))) (.leaf 21858 32768)) (.node (.node (.leaf 13666 65536) (.leaf 46434 65536)) (.node (.leaf 30050 65536) (.leaf 62818 65536))))) (.node (.node (.node (.leaf 3426 32768) (.node (.node (.leaf 19810 131072) (.node (.leaf 85346 262144) (.leaf 216418 262144))) (.node (.node (.leaf 52578 262144) (.node (.leaf 183650 524288) (.leaf 445794 524288))) (.leaf 118114 131072)))) (.node (.node (.node (.node (.leaf 11618 262144) (.node (.node (.leaf 142690 1048576) (.node (.node (.leaf 666978 4194304) (.leaf 2764130 4194304)) (.leaf 1715554 2097152))) (.leaf 404834 524288))) (.leaf 77154 131072)) (.node (.node (.leaf 44386 262144) (.leaf 175458 262144)) (.leaf 109922 131072))) (.node (.node (.node (.node (.node (.node (.leaf 28002 2097152) (.leaf 1076578 2097152)) (.leaf 552290 1048576)) (.node (.node (.leaf 290146 2097152) (.leaf 1338722 2097152)) (.node (.leaf 814434 2097152) (.leaf 1863010 2097152)))) (.leaf 159074 262144)) (.leaf 93538 131072)) (.leaf 60770 65536)))) (.node (.node (.node (.leaf 7522 65536) (.node (.leaf 40290 131072) (.node (.leaf 105826 262144) (.leaf 236898 262144)))) (.node (.leaf 23906 65536) (.node (.leaf 56674 131072) (.node (.node (.leaf 122210 524288) (.leaf 384354 524288)) (.leaf 253282 262144))))) (.node (.node (.leaf 15714 65536) (.node (.leaf 48482 131072) (.node (.node (.leaf 114018 524288) (.leaf 376162 524288)) (.leaf 245090 262144)))) (.leaf 32098 32768)))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 866 262144) (.leaf 131938 262144)) (.leaf 66402 131072)) (.node (.leaf 33634 131072) (.leaf 99170 131072))) (.node (.node (.node (.node (.leaf 17250 524288) (.node (.leaf 279394 1048576) (.node (.node (.node (.node (.leaf 803682 16777216) (.leaf 9192290 16777216)) (.leaf 4997986 8388608)) (.node (.leaf 2900834 8388608) (.leaf 7095138 8388608))) (.node (.leaf 1852258 4194304) (.leaf 3949410 4194304))))) (.node (.leaf 148322 524288) (.leaf 410466 524288))) (.node (.leaf 82786 262144) (.leaf 213858 262144))) (.leaf 50018 65536))) (.node (.node (.node (.node (.leaf 9058 262144) (.leaf 140130 262144)) (.leaf 74594 131072)) (.leaf 41826 65536)) (.node (.node (.leaf 25442 131072) (.leaf 90978 131072)) (.node (.node (.leaf 58210 262144) (.node (.leaf 189282 524288) (.leaf 451426 524288))) (.leaf 123746 131072))))) (.node (.node (.leaf 4962 32768) (.leaf 21346 32768)) (.leaf 13154 16384))) (.node (.node (.leaf 2914 16384) (.node (.leaf 11106 32768) (.leaf 27490 32768))) (.node (.node (.leaf 7010 32768) (.leaf 23394 32768)) (.leaf 15202 16384)))) (.node (.node (.node (.node (.leaf 1890 32768) (.node (.node (.leaf 18274 131072) (.node (.leaf 83810 262144) (.leaf 214882 262144))) (.node (.leaf 51042 131072) (.leaf 116578 131072)))) (.leaf 10082 16384)) (.node (.node (.leaf 5986 32768) (.leaf 22370 32768)) (.leaf 14178 16384))) (.node (.node (.node (.node (.node (.leaf 3938 131072) (.leaf 69474 131072)) (.node (.node (.leaf 36706 262144) (.leaf 167778 262144)) (.leaf 102242 131072))) (.node (.node (.node (.node (.leaf 20322 524288) (.leaf 282466 524288)) (.leaf 151394 262144)) (.leaf 85858 131072)) (.leaf 53090 65536))) (.node (.node (.leaf 12130 65536) (.node (.leaf 44898 131072) (.leaf 110434 131072))) (.leaf 28514 32768))) (.node (.node (.node (.leaf 8034 65536) (.leaf 40802 65536)) (.leaf 24418 32768)) (.node (.node (.leaf 16226 65536) (.leaf 48994 65536)) (.node (.leaf 32610 65536) (.leaf 65378 65536))))))))) (.node (.node (.node (.node (.node (.node (.leaf 226 16384) (.leaf 8418 16384)) (.leaf 4322 8192)) (.node (.node (.node (.leaf 2274 32768) (.node (.leaf 18658 65536) (.node (.leaf 51426 131072) (.leaf 116962 131072)))) (.leaf 10466 16384)) (.leaf 6370 8192))) (.leaf 1250 2048)) (.node (.node (.node (.leaf 738 8192) (.node (.node (.leaf 4834 32768) (.node (.leaf 21218 65536) (.node (.leaf 53986 131072) (.leaf 119522 131072)))) (.leaf 13026 16384))) (.leaf 2786 4096)) (.node (.leaf 1762 4096) (.node (.leaf 3810 8192) (.leaf 7906 8192))))) (.node (.node (.node (.node (.node (.leaf 482 16384) (.leaf 8674 16384)) (.node (.node (.leaf 4578 32768) (.leaf 20962 32768)) (.node (.leaf 12770 32768) (.leaf 29154 32768)))) (.node (.node (.leaf 2530 16384) (.leaf 10722 16384)) (.node (.node (.node (.leaf 6626 65536) (.node (.node (.leaf 39394 262144) (.leaf 170466 262144)) (.leaf 104930 131072))) (.leaf 23010 32768)) (.node (.node (.leaf 14818 65536) (.leaf 47586 65536)) (.node (.leaf 31202 65536) (.node (.leaf 63970 131072) (.leaf 129506 131072))))))) (.node (.node (.node (.node (.leaf 1506 32768) (.node (.leaf 17890 65536) (.leaf 50658 65536))) (.leaf 9698 16384)) (.node (.node (.leaf 5602 32768) (.leaf 21986 32768)) (.leaf 13794 16384))) (.node (.node (.node (.node (.leaf 3554 65536) (.node (.leaf 36322 131072) (.leaf 101858 131072))) (.leaf 19938 32768)) (.leaf 11746 16384)) (.leaf 7650 8192)))) (.leaf 994 1024))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem trie_check02 : coverTrie02.check 2 5 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem coverTrie02_cylinders :
    coverTrie02.cylinders =
      leavesGroup02.map (fun leaf => (leaf.1, 2 ^ leaf.2.1)) := by
  decide +kernel

theorem leavesGroup02_shape :
    (leavesGroup02.all fun leaf =>
      decide (leaf.1 < 2 ^ leaf.2.1) &&
      leaf.2.2.all fun j =>
        decide (1 ≤ j.natAbs ∧ j.natAbs ≤ 1885)) = true := by
  simp only [leavesGroup02, leavesGlobal02_01, leavesGlobal02_02, leavesGlobal02_03, leavesGlobal02_04, leavesGlobal02_05, leavesGlobal02_06, leavesGlobal02_07, leavesGlobal02_08, leavesGlobal02_09, leavesGlobal02_10, leavesGlobal02_11, leavesGlobal02_12, leavesGlobal02_13, leavesGlobal02_14, List.all_append,
    leavesGlobal_shape_of leavesChunk02_01_shape.2 table02_01_shape,
    leavesGlobal_shape_of leavesChunk02_02_shape.2 table02_02_shape,
    leavesGlobal_shape_of leavesChunk02_03_shape.2 table02_03_shape,
    leavesGlobal_shape_of leavesChunk02_04_shape.2 table02_04_shape,
    leavesGlobal_shape_of leavesChunk02_05_shape.2 table02_05_shape,
    leavesGlobal_shape_of leavesChunk02_06_shape.2 table02_06_shape,
    leavesGlobal_shape_of leavesChunk02_07_shape.2 table02_07_shape,
    leavesGlobal_shape_of leavesChunk02_08_shape.2 table02_08_shape,
    leavesGlobal_shape_of leavesChunk02_09_shape.2 table02_09_shape,
    leavesGlobal_shape_of leavesChunk02_10_shape.2 table02_10_shape,
    leavesGlobal_shape_of leavesChunk02_11_shape.2 table02_11_shape,
    leavesGlobal_shape_of leavesChunk02_12_shape.2 table02_12_shape,
    leavesGlobal_shape_of leavesChunk02_13_shape.2 table02_13_shape,
    leavesGlobal_shape_of leavesChunk02_14_shape.2 table02_14_shape, Bool.and_self]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_leaves_global02 :
    (leavesGroup02.all (leafCheckImg endsAt)) = true := by
  simp only [leavesGroup02, List.all_append,
    leavesGlobal02_01_all endsAt endsAt_natAbs table02_01_endsAt,
    leavesGlobal02_02_all endsAt endsAt_natAbs table02_02_endsAt,
    leavesGlobal02_03_all endsAt endsAt_natAbs table02_03_endsAt,
    leavesGlobal02_04_all endsAt endsAt_natAbs table02_04_endsAt,
    leavesGlobal02_05_all endsAt endsAt_natAbs table02_05_endsAt,
    leavesGlobal02_06_all endsAt endsAt_natAbs table02_06_endsAt,
    leavesGlobal02_07_all endsAt endsAt_natAbs table02_07_endsAt,
    leavesGlobal02_08_all endsAt endsAt_natAbs table02_08_endsAt,
    leavesGlobal02_09_all endsAt endsAt_natAbs table02_09_endsAt,
    leavesGlobal02_10_all endsAt endsAt_natAbs table02_10_endsAt,
    leavesGlobal02_11_all endsAt endsAt_natAbs table02_11_endsAt,
    leavesGlobal02_12_all endsAt endsAt_natAbs table02_12_endsAt,
    leavesGlobal02_13_all endsAt endsAt_natAbs table02_13_endsAt,
    leavesGlobal02_14_all endsAt endsAt_natAbs table02_14_endsAt, Bool.and_self]

theorem path_all_group02 {V W : Nat -> Nat}
    (hadm : ∀ f ∈ helpers, ∀ z, V (eval f z) < W z)
    (z : Nat) (hz : z % 32 = 2) :
    PathAbs V (W z) (B z) (9 * B z - 1) := by
  obtain ⟨rp, hrp, hzrp⟩ :=
    CoverTrie.exists_of_check (t := coverTrie02) (r := 2)
      (d := 5) (z := z) trie_check02 hz
  rw [coverTrie02_cylinders] at hrp
  obtain ⟨leaf, hleaf, hleaf_eq⟩ := List.mem_map.mp hrp
  obtain ⟨r, d, path⟩ := leaf
  simp only at hleaf_eq
  have hshape := List.all_eq_true.mp leavesGroup02_shape
    (r, d, path) hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
  have hcheck := List.all_eq_true.mp all_leaves_global02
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

#print axioms trie_check02
#print axioms coverTrie02_cylinders
#print axioms leavesGroup02_shape
#print axioms all_leaves_global02
#print axioms path_all_group02

end R329Forest
