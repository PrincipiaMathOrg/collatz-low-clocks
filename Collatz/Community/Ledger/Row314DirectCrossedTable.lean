import Collatz.Community.Ledger.Row314DirectShieldCrossings
import Collatz.Community.Ledger.Row314GraphModularAvoid

namespace CollatzConjecture.Row314DirectCrossedTable

open Row314DirectShieldCrossings (Root Certified purchase_promoted purchase_batch)
open Row314BatchPointed (Discounted weight)
open Original54CrossedRank (Swapped)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

def terminalRays : Root → List Row314GraphModularAvoid.Ray
  | .row6 => [(1776,16384)]
  | .row29 => []
  | .row31 => [(18686,24576),(33370878,100663296),(83702526,905969664),(196300426,2415919104),(385692414,905969664),(687682302,905969664),(501855359390,587068342272),(760852976030,21134460321792),(1179556960606,1391569403904)]
  | .row35 => [(57,144),(62473643,100663296),(168563591,402653184),(207515295,805306368),(610168479,805306368)]
  | .row40 => []

def TerminalPhase (f : Root) (v : ℕ) : Prop :=
  ∃ s∈terminalRays f, Row314GraphModularAvoid.In s v

structure Page (f : Root) where
  bits : ℕ
  clock : ℕ
  residues : List ℕ
  sound : residues.all (fun r => decide (Certified f r bits clock))=true
  separated : residues.all (fun r => (terminalRays f).all (Row314GraphModularAvoid.disjoint r (2^bits)))=true

private def row6page0 : Page .row6 :=
  ⟨11,27,[203],by decide +kernel,by decide +kernel⟩

private def row6page1 : Page .row6 :=
  ⟨12,28,[3139],by decide +kernel,by decide +kernel⟩

private def row6page2 : Page .row6 :=
  ⟨13,29,[3743,4163,5579],by decide +kernel,by decide +kernel⟩

private def row6page3 : Page .row6 :=
  ⟨14,30,[195,2115,3531,5356,5359,8899,9613,11787,13201,13983,14443,15323],by decide +kernel,by decide +kernel⟩

private def row6page4 : Page .row6 :=
  ⟨15,31,[4803,7691,9105,9539,9995,10561,11907,13357,15243,15601,17644,17647,18548,20484,21901,22280,22595,24011,24178,25684],by decide +kernel,by decide +kernel⟩

private def row6page5 : Page .row6 :=
  ⟨15,31,[26191,26271,27089,27611,29031,29908,31391],by decide +kernel,by decide +kernel⟩

private def row6page6 : Page .row6 :=
  ⟨16,32,[267,989,1615,1695,3514,4455,8909,9181,10356,11643,11767,12995,14403,15883,15956,16036,17361,17731,17762,17876],by decide +kernel,by decide +kernel⟩

private def row6page7 : Page .row6 :=
  ⟨16,32,[18753,20207,20614,21549,21716,23199,23435,24683,25836,25875,28676,28751,29131,30093,31591,31633,32370,33124,34571,35122],by decide +kernel,by decide +kernel⟩

private def row6page8 : Page .row6 :=
  ⟨16,32,[35803,48587,48685,50065,50260,51665,52867,52972,54431,55696,55812,58607,60530,61983,62885,62939,62987],by decide +kernel,by decide +kernel⟩

private def row29page0 : Page .row29 :=
  ⟨10,34,[918],by decide +kernel,by decide +kernel⟩

private def row29page1 : Page .row29 :=
  ⟨11,35,[201,662,1035,1394],by decide +kernel,by decide +kernel⟩

private def row29page2 : Page .row29 :=
  ⟨12,36,[523,652,819,975,978,2929,3954],by decide +kernel,by decide +kernel⟩

private def row29page3 : Page .row29 :=
  ⟨13,37,[641,1291,1506,1547,2542,2990,3094,3546,5327,5583,5939,6001,6387,6711,7345,8146],by decide +kernel,by decide +kernel⟩

private def row29page4 : Page .row29 :=
  ⟨14,38,[942,1164,1521,2002,2070,3299,3457,3891,4195,4246,4339,4646,4663,5218,5586,7537,7691,8049,8771,9155],by decide +kernel,by decide +kernel⟩

private def row29page5 : Page .row29 :=
  ⟨14,38,[9393,10387,11531,11727,12579,13423,14643,15567,15842],by decide +kernel,by decide +kernel⟩

private def row29page6 : Page .row29 :=
  ⟨15,39,[195,207,291,1932,3532,3867,4201,4474,4481,5038,5260,5297,5419,6166,6257,6354,7594,7780,7805,8435],by decide +kernel,by decide +kernel⟩

private def row29page7 : Page .row29 :=
  ⟨15,39,[8690,8755,8759,8978,9074,9314,9682,10411,11471,12555,12867,13769,14290,14379,14714,15587,15603,15823,15927,16483],by decide +kernel,by decide +kernel⟩

private def row29page8 : Page .row29 :=
  ⟨15,39,[16707,17254,17563,17567,17614,17836,17907,18049,18582,18716,18769,19017,19938,20329,20337,21443,22001,23238,23819,24371],by decide +kernel,by decide +kernel⟩

private def row29page9 : Page .row29 :=
  ⟨15,39,[25711,25985,26585,26667,26801,26931,27106,27942,28017,28171,28325,30867,32202],by decide +kernel,by decide +kernel⟩

private def row29page10 : Page .row29 :=
  ⟨16,40,[567,755,779,849,1122,1135,2219,2355,2918,2922,2935,3203,3482,4287,5359,5577,6243,6698,7991,8466],by decide +kernel,by decide +kernel⟩

private def row29page11 : Page .row29 :=
  ⟨16,40,[8515,8881,9375,10577,10825,10851,11127,11203,11746,12666,13170,13218,13611,13809,14546,14810,15019,15972,16691,16799],by decide +kernel,by decide +kernel⟩

private def row29page12 : Page .row29 :=
  ⟨16,40,[16899,17170,17429,18723,19585,19663,19825,20259,22299,22482,22675,23779,24010,24085,24783,24833,26099,26241,26259,27746],by decide +kernel,by decide +kernel⟩

private def row29page13 : Page .row29 :=
  ⟨16,40,[28529,28860,29282,29614,29967,30308,30657,30742,32011,33011,33331,33779,34177,34258,35298,37131,37201,37443,39290,39538],by decide +kernel,by decide +kernel⟩

private def row29page14 : Page .row29 :=
  ⟨16,40,[40399,41155,41873,42879,42892,43953,43974,44905,45026,46257,47049,48183,48947,49650,51059,51377,52518,52747,53436,54118],by decide +kernel,by decide +kernel⟩

private def row29page15 : Page .row29 :=
  ⟨16,40,[54543,54986,55466,55479,56563,56817,56887,57330,57443,57635,57859,58796,59542,59570,59676,59769,60082,60882,61211,61825],by decide +kernel,by decide +kernel⟩

private def row29page16 : Page .row29 :=
  ⟨16,40,[62403,62604,62833,63050,64067,64938],by decide +kernel,by decide +kernel⟩

private def row31page0 : Page .row31 :=
  ⟨8,36,[38],by decide +kernel,by decide +kernel⟩

private def row31page1 : Page .row31 :=
  ⟨9,37,[102,354],by decide +kernel,by decide +kernel⟩

private def row31page2 : Page .row31 :=
  ⟨10,38,[44,153,159,253,375,390,486,657,738],by decide +kernel,by decide +kernel⟩

private def row31page3 : Page .row31 :=
  ⟨11,39,[119,178,455,509,921,930,994,1158,1174,1324,1425,1439,1551,1766],by decide +kernel,by decide +kernel⟩

private def row31page4 : Page .row31 :=
  ⟨12,40,[99,305,482,503,631,637,662,690,780,914,967,1254,1442,1501,1567,1809,1937,2045,2171,2442],by decide +kernel,by decide +kernel⟩

private def row31page5 : Page .row31 :=
  ⟨12,40,[2818,2860,2975,3087,3481,3590,3707,3718],by decide +kernel,by decide +kernel⟩

private def row31page6 : Page .row31 :=
  ⟨13,41,[15,95,183,418,518,1489,1506,1516,1804,1807,2383,2427,2518,3033,3261,3270,3703,3842,3884,3999],by decide +kernel,by decide +kernel⟩

private def row31page7 : Page .row31 :=
  ⟨13,41,[4573,4639,5009,5042,5319,5425,5526,5623,5741,5782,5794,5873,6374,6553,6770,6790,6929,7047,7165,7453],by decide +kernel,by decide +kernel⟩

private def row31page8 : Page .row31 :=
  ⟨13,41,[7562,7805,7858,8010,8082,8135],by decide +kernel,by decide +kernel⟩

private def row31page9 : Page .row31 :=
  ⟨14,42,[1030,1261,1309,1661,1714,1836,2079,2290,2316,2375,2771,2850,2994,3537,3575,3734,3870,4354,4431,4566],by decide +kernel,by decide +kernel⟩

private def row31page10 : Page .row31 :=
  ⟨14,42,[4999,5245,5369,5462,5751,5772,5937,6159,6239,6351,6621,6662,7335,7441,7574,7810,7948,8074,8601,8838],by decide +kernel,by decide +kernel⟩

private def row31page11 : Page .row31 :=
  ⟨14,42,[9393,9405,9986,10130,10143,10150,10183,10205,10290,10423,10658,10671,10759,11357,11463,11530,11569,11574,11885,11938],by decide +kernel,by decide +kernel⟩

private def row31page12 : Page .row31 :=
  ⟨14,42,[12017,12047,12518,12914,13073,13078,13273,13309,13510,13706,13714,13923,14154,14327,14479,14677,14879,15249,15477,15842],by decide +kernel,by decide +kernel⟩

private def row31page13 : Page .row31 :=
  ⟨15,43,[25,230,258,433,470,1021,1078,1119,1366,1426,1553,1841,1866,1975,2186,2223,2255,2525,2540,2909],by decide +kernel,by decide +kernel⟩

private def row31page14 : Page .row31 :=
  ⟨15,43,[3061,3423,3478,3554,4285,4561,4620,4742,4879,5266,5932,5987,6175,6327,6343,6386,6589,6765,6818,7090],by decide +kernel,by decide +kernel⟩

private def row31page15 : Page .row31 :=
  ⟨15,43,[7434,7671,7830,9034,9069,9095,9177,9341,9574,10231,10255,10525,11039,11473,11526,12344,12492,12828,12898,14205],by decide +kernel,by decide +kernel⟩

private def row31page16 : Page .row31 :=
  ⟨15,43,[14258,14301,14421,14534,14556,14604,14663,14850,15138,15825,16113,16158,16263,16433,16719,16750,17010,17113,17169,17174],by decide +kernel,by decide +kernel⟩

private def row31page17 : Page .row31 :=
  ⟨15,43,[17802,18039,18060,18526,18567,18575,18773,18954,19001,19165,19623,19729,20098,20362,20515,20889,21446,21681,21741,21974],by decide +kernel,by decide +kernel⟩

private def row31page18 : Page .row31 :=
  ⟨15,43,[22034,22418,22471,22578,22946,23276,23281,24178,24335,24770,24823,24982,25798,26211,26482,26719,27142,27167,27537,27831],by decide +kernel,by decide +kernel⟩

private def row31page19 : Page .row31 :=
  ⟨15,43,[28428,28886,29702,29885,29981,30031,30333,30386,30466,30623,30630,30681,30776,30799,31143,31151,31239,31442,31618,31837],by decide +kernel,by decide +kernel⟩

private def row31page20 : Page .row31 :=
  ⟨15,43,[31943,32049,32054,32120,32365,32418,32422],by decide +kernel,by decide +kernel⟩

private def row31page21 : Page .row31 :=
  ⟨16,44,[278,903,1149,1222,1334,1356,1382,1635,1671,1802,2063,2293,2333,2961,3526,4239,4423,4437,4475,4893],by decide +kernel,by decide +kernel⟩

private def row31page22 : Page .row31 :=
  ⟨16,44,[4898,5126,5775,6109,6342,6385,6658,6815,7102,7405,8298,8399,8558,8625,8982,9031,9190,9330,9383,9489],by decide +kernel,by decide +kernel⟩

private def row31page23 : Page .row31 :=
  ⟨16,44,[9506,9558,9610,9858,9981,10033,10198,10732,10956,11615,11670,11722,12151,12934,13842,13991,14159,14466,14535,14781],by decide +kernel,by decide +kernel⟩

private def row31page24 : Page .row31 :=
  ⟨16,44,[14957,15001,15010,15158,16055,16578,16604,16631,16790,16903,17226,17501,17784,18527,18652,18777,18905,19037,19295,19462],by decide +kernel,by decide +kernel⟩

private def row31page25 : Page .row31 :=
  ⟨16,44,[20536,20694,21036,21649,21693,22162,22274,22302,22431,22461,22584,22607,22796,22959,23862,23894,24204,24263,24350,24369],by decide +kernel,by decide +kernel⟩

private def row31page26 : Page .row31 :=
  ⟨16,44,[24422,24455,24601,24607,24685,24738,24806,24906,24911,25167,25553,25597,25623,25654,26002,26129,26252,26551,26898,27146],by decide +kernel,by decide +kernel⟩

private def row31page27 : Page .row31 :=
  ⟨16,44,[27485,27773,28554,29196,29353,29455,29873,30508,30770,30962,31622,31666,32247,32406,32678,32733,32748,33151,34183,34674],by decide +kernel,by decide +kernel⟩

private def row31page28 : Page .row31 :=
  ⟨16,44,[35359,35526,35895,36049,36102,36575,37068,37132,37474,37742,37917,38173,38525,38578,38745,38930,38997,39326,39335,39618],by decide +kernel,by decide +kernel⟩

private def row31page29 : Page .row31 :=
  ⟨16,44,[39634,39741,39810,39921,40689,41009,41218,41339,41430,41586,41689,41745,42079,42354,42890,43151,43215,43349,43485,43734],by decide +kernel,by decide +kernel⟩

private def row31page30 : Page .row31 :=
  ⟨16,44,[44189,44209,45106,45245,45282,45393,45974,46022,46317,46550,46555,47287,47314,48394,48817,49583,49591,49714,50029,50137],by decide +kernel,by decide +kernel⟩

private def row31page31 : Page .row31 :=
  ⟨16,44,[50627,51119,51191,51718,51807,51990,51999,52407,52626,53004,54543,54607,54973,55165,55206,55218,55257,55366,55554,55623],by decide +kernel,by decide +kernel⟩

private def row31page32 : Page .row31 :=
  ⟨16,44,[55815,56098,56413,56519,56625,56696,56785,56941,56994,56998,57586,57709,58442,58737,58999,59089,59210,59486,59527,59530],by decide +kernel,by decide +kernel⟩

private def row31page33 : Page .row31 :=
  ⟨16,44,[59567,59961,60125,60514,60583,60689,60898,61058,61849,61905,62610,62730,63070,63331,63378,63431,63519,63545,63774,63906],by decide +kernel,by decide +kernel⟩

private def row31page34 : Page .row31 :=
  ⟨16,44,[64236,64241,64946,65138,65295,65527],by decide +kernel,by decide +kernel⟩

private def row35page0 : Page .row35 :=
  ⟨8,36,[123],by decide +kernel,by decide +kernel⟩

private def row35page1 : Page .row35 :=
  ⟨9,37,[183,443],by decide +kernel,by decide +kernel⟩

private def row35page2 : Page .row35 :=
  ⟨10,38,[55,385,494,500,594,716,731,827,998],by decide +kernel,by decide +kernel⟩

private def row35page3 : Page .row35 :=
  ⟨11,39,[238,247,311,475,491,641,742,756,868,1083,1484,1543,1820,1874],by decide +kernel,by decide +kernel⟩

private def row35page4 : Page .row35 :=
  ⟨12,40,[87,129,244,356,750,859,976,987,1464,1670,1847,1868,1996,2002,2027,2055,2145,2279,2332,2619],by decide +kernel,by decide +kernel⟩

private def row35page5 : Page .row35 :=
  ⟨12,40,[2807,2866,2932,3174,3302,3410,3536,3807],by decide +kernel,by decide +kernel⟩

private def row35page6 : Page .row35 :=
  ⟨13,41,[302,530,539,972,1111,1153,1268,1842,1908,2278,2311,2588,2694,2795,2892,3010,3051,3063,3142,3643],by decide +kernel,by decide +kernel⟩

private def row35page7 : Page .row35 :=
  ⟨13,41,[3822,4039,4059,4198,4316,4434,4722,4831,5074,5127,5279,5351,5404,5476,5556,5644,5879,5979,6950,6967],by decide +kernel,by decide +kernel⟩

private def row35page8 : Page .row35 :=
  ⟨13,41,[6977,7265,7268,7844,7888,7979],by decide +kernel,by decide +kernel⟩

private def row35page9 : Page .row35 :=
  ⟨14,42,[434,540,607,646,651,962,1015,1094,1124,1595,1991,2150,2155,2350,2386,2587,2783,2791,3000,3231],by decide +kernel,by decide +kernel⟩

private def row35page10 : Page .row35 :=
  ⟨14,42,[3404,3556,3754,3956,4326,4554,4919,6491,6722,6770,7122,7175,7297,7540,7751,7777,7836,8232,8311,8455],by decide +kernel,by decide +kernel⟩

private def row35page11 : Page .row35 :=
  ⟨14,42,[8998,9036,9195,9331,9815,9892,10027,10460,10706,10830,10923,11212,11233,11398,11620,11700,11812,12082,12123,12796],by decide +kernel,by decide +kernel⟩

private def row35page12 : Page .row35 :=
  ⟨14,42,[12902,13035,13271,13409,13535,14062,14299,14854,14866,15447,15591,15604,15611,15644,15666,15751,15884,16119,16132,16220],by decide +kernel,by decide +kernel⟩

private def row35page13 : Page .row35 :=
  ⟨15,43,[116,550,603,1421,1569,1905,1975,3282,3335,3378,3498,3611,3633,3681,3740,3927,4215,4902,5190,5235],by decide +kernel,by decide +kernel⟩

private def row35page14 : Page .row35 :=
  ⟨15,43,[5340,5510,5796,5827,6087,6190,6246,6251,6879,7116,7137,7603,7644,7652,7850,8031,8078,8242,8700,8806],by decide +kernel,by decide +kernel⟩

private def row35page15 : Page .row35 :=
  ⟨15,43,[9175,9439,9592,9966,10523,10758,10818,11051,11111,11495,11548,11655,12023,12353,12358,13255,13412,13847,13900,14059],by decide +kernel,by decide +kernel⟩

private def row35page16 : Page .row35 :=
  ⟨15,43,[14875,15288,15559,15796,16219,16244,16614,16908,17505,17963,18779,18962,19058,19108,19410,19463,19543,19700,19707,19758],by decide +kernel,by decide +kernel⟩

private def row35page17 : Page .row35 :=
  ⟨15,43,[19853,19876,20220,20228,20316,20519,20695,20914,21020,21126,21131,21197,21442,21495,21499,21870,22075,22103,22278,22315],by decide +kernel,by decide +kernel⟩

private def row35page18 : Page .row35 :=
  ⟨15,43,[22866,22923,22964,23211,23271,23398,23686,23711,23820,24031,24068,24100,24370,24385,24754,24906,25268,25323,25399,26130],by decide +kernel,by decide +kernel⟩

private def row35page19 : Page .row35 :=
  ⟨15,43,[26406,26465,26587,26724,27111,27777,27832,28020,28172,28188,28231,28434,28610,28663,28935,29279,29516,29675,30879,30914],by decide +kernel,by decide +kernel⟩

private def row35page20 : Page .row35 :=
  ⟨15,43,[30940,31022,31186,31419,32076,32100,32370],by decide +kernel,by decide +kernel⟩

private def row35page21 : Page .row35 :=
  ⟨16,44,[43,498,518,1415,1554,1591,1702,2283,2331,2626,2859,2864,3596,3623,4703,5126,5892,5900,6023,6338],by decide +kernel,by decide +kernel⟩

private def row35page22 : Page .row35 :=
  ⟨16,44,[6446,6936,7428,7500,8027,8116,8299,8308,8716,8935,9313,10852,10916,11282,11474,11515,11527,11566,11675,11863],by decide +kernel,by decide +kernel⟩

private def row35page23 : Page .row35 :=
  ⟨16,44,[11932,12124,12407,12722,12828,12934,13005,13094,13250,13303,13307,13895,14018,14751,15046,15308,15398,15519,15795,15836],by decide +kernel,by decide +kernel⟩

private def row35page24 : Page .row35 :=
  ⟨16,44,[15839,15876,16270,16434,16823,16892,16998,17207,17367,18158,18214,18919,19039,19379,19640,19687,19740,19828,19854,20083],by decide +kernel,by decide +kernel⟩

private def row35page25 : Page .row35 :=
  ⟨16,44,[20215,20545,20550,21255,21447,21604,21836,22123,22748,22994,23067,23179,23201,23227,23480,23516,23647,23908,24138,24178],by decide +kernel,by decide +kernel⟩

private def row35page26 : Page .row35 :=
  ⟨16,44,[24806,25371,26084,26268,26282,26320,26738,26743,26971,27620,27954,28187,28230,28503,28660,28947,29250,30143,30244,30403],by decide +kernel,by decide +kernel⟩

private def row35page27 : Page .row35 :=
  ⟨16,44,[30470,30827,30876,31035,31175,31228,31334,31351,31403,31455,31703,31826,31878,32043,32577,32801,33460,33515,33567,33996],by decide +kernel,by decide +kernel⟩

private def row35page28 : Page .row35 :=
  ⟨16,44,[34779,35687,35836,36004,36311,36380,36626,36802,36846,36855,37003,37900,38423,38449,38476,38635,38748,39071,39346,39629],by decide +kernel,by decide +kernel⟩

private def row35page29 : Page .row35 :=
  ⟨16,44,[40372,40497,40622,40750,40882,41140,41307,42381,42539,42881,43494,43538,44007,44119,44147,44276,44306,44429,44452,44641],by decide +kernel,by decide +kernel⟩

private def row35page30 : Page .row35 :=
  ⟨16,44,[44804,45707,45739,46049,46108,46195,46214,46267,46300,46446,46452,46530,46583,46651,46751,46756,47012,47398,47442,47468],by decide +kernel,by decide +kernel⟩

private def row35page31 : Page .row35 :=
  ⟨16,44,[47499,47847,47974,48097,48396,48743,48991,49330,49618,50399,51041,51198,51300,51718,52353,52615,52807,53467,53511,54092],by decide +kernel,by decide +kernel⟩

private def row35page32 : Page .row35 :=
  ⟨16,44,[54251,54523,54578,54593,54996,56028,56519,57204,57371,57740,57894,57947,58420,58913,58977,59319,59587,59762,60018,60370],by decide +kernel,by decide +kernel⟩

private def row35page33 : Page .row35 :=
  ⟨16,44,[60423,60590,60775,60842,61171,61180,61463,61479,61586,61655,61766,62534,62854,63063,63184,63275,63431,63534,63590,63924],by decide +kernel,by decide +kernel⟩

private def row35page34 : Page .row35 :=
  ⟨16,44,[64199,64735,64996,65060,65194,65330],by decide +kernel,by decide +kernel⟩

private def row40page0 : Page .row40 :=
  ⟨8,38,[172],by decide +kernel,by decide +kernel⟩

private def row40page1 : Page .row40 :=
  ⟨9,39,[492],by decide +kernel,by decide +kernel⟩

private def row40page2 : Page .row40 :=
  ⟨10,40,[364],by decide +kernel,by decide +kernel⟩

private def row40page3 : Page .row40 :=
  ⟨11,41,[620,1436],by decide +kernel,by decide +kernel⟩

private def row40page4 : Page .row40 :=
  ⟨12,42,[108,1560,2550,2972],by decide +kernel,by decide +kernel⟩

private def row40page5 : Page .row40 :=
  ⟨13,43,[1132,1686,1692,3996,4178,4535,4632,5622,5843,5964,7388,7743,8100],by decide +kernel,by decide +kernel⟩

private def row40page6 : Page .row40 :=
  ⟨14,44,[47,1244,1471,1956,2348,3062,3795,5743,6226,6680,6932,7276,7670,9308,9791,10140,11606,11926,11932,12316],by decide +kernel,by decide +kernel⟩

private def row40page7 : Page .row40 :=
  ⟨14,44,[14290,14451,14454,14455,14775,15164,15716,15884,16204],by decide +kernel,by decide +kernel⟩

private def row40page8 : Page .row40 :=
  ⟨15,45,[28,484,1327,1647,1907,1910,2130,2584,2876,3574,4758,4764,5075,5708,6188,6706,7158,7346,7607,7830],by decide +kernel,by decide +kernel⟩

private def row40page9 : Page .row40 :=
  ⟨15,45,[7836,7926,9036,10194,10454,10460,10679,11000,11372,11620,12108,12722,13303,13532,13622,14236,14726,15059,15702,17890],by decide +kernel,by decide +kernel⟩

private def row40page10 : Page .row40 :=
  ⟨15,45,[18547,18550,18551,19004,19007,19220,19980,21596,22079,22828,23279,24228,24275,24596,26131,27556,28392,28498,28719,28980],by decide +kernel,by decide +kernel⟩

private def row40page11 : Page .row40 :=
  ⟨15,45,[29926,29932,30143,30628,31826],by decide +kernel,by decide +kernel⟩

private def row40page12 : Page .row40 :=
  ⟨16,46,[20,844,1356,1366,1827,2808,3411,3519,3816,4214,5111,5567,5637,6052,6534,7058,7510,8263,8742,10358],by decide +kernel,by decide +kernel⟩

private def row40page13 : Page .row40 :=
  ⟨16,46,[10776,10799,10815,11327,11416,11766,11798,11804,12758,13267,14652,14898,15229,15538,16024,16036,16338,16968,18386,18448],by decide +kernel,by decide +kernel⟩

private def row40page14 : Page .row40 :=
  ⟨16,46,[18460,18871,19704,20300,20788,20914,21302,21308,21734,21740,21864,22511,22725,23620,23634,24146,24604,26082,26476,26486],by decide +kernel,by decide +kernel⟩

private def row40page15 : Page .row40 :=
  ⟨16,46,[26788,27452,27736,27740,29061,29334,29340,29788,29852,30271,30284,30323,30327,31756,32484,32486,32492,33048,34596,34863],by decide +kernel,by decide +kernel⟩

private def row40page16 : Page .row40 :=
  ⟨16,46,[35030,35036,35332,35548,35948,36911,36979,36983,38182,38412,38812,39730,40290,40559,40722,41036,41260,42287,42607,42930],by decide +kernel,by decide +kernel⟩

private def row40page17 : Page .row40 :=
  ⟨16,46,[43090,43123,43127,43301,43580,44359,44556,45517,45523,46938,47404,47415,47855,48375,48790,48796,48844,48851,48886,49264],by decide +kernel,by decide +kernel⟩

private def row40page18 : Page .row40 :=
  ⟨16,46,[49798,50532,50707,51219,52132,52275,52580,52644,53074,54492,54582,56019,56707,57555,57828,58132,58358,59251,60180,60246],by decide +kernel,by decide +kernel⟩

private def row40page19 : Page .row40 :=
  ⟨16,46,[60976,63532,63826,64502,64951],by decide +kernel,by decide +kernel⟩

def pages : (f : Root) → List (Page f)
  | .row6 => [row6page0,row6page1,row6page2,row6page3,row6page4,row6page5,row6page6,row6page7,row6page8]
  | .row29 => [row29page0,row29page1,row29page2,row29page3,row29page4,row29page5,row29page6,row29page7,row29page8,row29page9,row29page10,row29page11,row29page12,row29page13,row29page14,row29page15,row29page16]
  | .row31 => [row31page0,row31page1,row31page2,row31page3,row31page4,row31page5,row31page6,row31page7,row31page8,row31page9,row31page10,row31page11,row31page12,row31page13,row31page14,row31page15,row31page16,row31page17,row31page18,row31page19,row31page20,row31page21,row31page22,row31page23,row31page24,row31page25,row31page26,row31page27,row31page28,row31page29,row31page30,row31page31,row31page32,row31page33,row31page34]
  | .row35 => [row35page0,row35page1,row35page2,row35page3,row35page4,row35page5,row35page6,row35page7,row35page8,row35page9,row35page10,row35page11,row35page12,row35page13,row35page14,row35page15,row35page16,row35page17,row35page18,row35page19,row35page20,row35page21,row35page22,row35page23,row35page24,row35page25,row35page26,row35page27,row35page28,row35page29,row35page30,row35page31,row35page32,row35page33,row35page34]
  | .row40 => [row40page0,row40page1,row40page2,row40page3,row40page4,row40page5,row40page6,row40page7,row40page8,row40page9,row40page10,row40page11,row40page12,row40page13,row40page14,row40page15,row40page16,row40page17,row40page18,row40page19]

def Covered (f : Root) (v : ℕ) : Prop :=
  ∃ page∈pages f, v%2^page.bits∈page.residues

theorem witness {f v} (hit : Covered f v) :
    ∃ r k j z, v=r+2^k*z ∧ Certified f r k j := by
  obtain ⟨page,_,mem⟩ := hit
  exact ⟨_,_,_,_,(Nat.mod_add_div v (2^page.bits)).symm,
    of_decide_eq_true (List.all_eq_true.mp page.sound _ mem)⟩

theorem outside {f v} (hit : Covered f v) : ¬TerminalPhase f v := by
  obtain ⟨page,_,mem⟩ := hit
  rintro ⟨s,sm,phase⟩
  have ok := List.all_eq_true.mp (List.all_eq_true.mp page.separated _ mem) s sm
  have miss := Row314GraphModularAvoid.disjoint_sound ok (v/2^page.bits)
  rw [Nat.mod_add_div] at miss
  exact miss phase

theorem promoted {f v} (hit : Covered f v) (E : ℕ → Prop) (L : ℕ) :
    Swapped (Row314MiddleRaise.weight E L) (f.buyer v) := by
  obtain ⟨r,k,j,z,rfl,ok⟩ := witness hit
  exact purchase_promoted ok z E L

theorem uniform_promoted {f v} (hit : Covered f v) (E : ℕ → Prop) (L : ℕ) :
    TriplingRankWall.Uniform (Row314MiddleRaise.weight E L) (f.buyer v) :=
  fun _ inv below => Original54CrossedRank.buy inv (promoted hit E L) below

theorem batch {f v} (hit : Covered f v) (unmarked : ¬Discounted (f.buyer v)) :
    Swapped weight (f.buyer v) := by
  obtain ⟨r,k,j,z,rfl,ok⟩ := witness hit
  exact purchase_batch ok z unmarked

theorem batch_of_localization {f v} (hit : Covered f v)
    (localized : Discounted (f.buyer v) → TerminalPhase f v) : Swapped weight (f.buyer v) :=
  batch hit (fun marked => outside hit (localized marked))

def entries (f : Root) := ((pages f).map (fun g => g.residues.length)).sum
def multiplicity (f : Root) := ((pages f).map (fun g => g.residues.length*2^(16-g.bits))).sum

theorem sizes :
    (entries .row6=101 ∧ multiplicity .row6=231) ∧
    (entries .row29=256 ∧ multiplicity .row29=820) ∧
    (entries .row31=593 ∧ multiplicity .row31=3232) ∧
    (entries .row35=593 ∧ multiplicity .row35=3232) ∧
    (entries .row40=261 ∧ multiplicity .row40=1071) := by decide +kernel

#print axioms sizes
#print axioms uniform_promoted
#print axioms batch_of_localization
end CollatzConjecture.Row314DirectCrossedTable
