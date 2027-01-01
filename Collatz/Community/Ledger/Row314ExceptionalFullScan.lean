import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314ExceptionalOwnerSieve
import Collatz.Community.Ledger.Row314ExceptionalMiddleOwner

/-! Certified projection from terminal hits to the physical caller.
Use the original recursive graph, including rebased dependencies. For the eighteen remaining rays in n-0e5ce419b2, a genuine terminal
forces an excluded caller phase or the special Middle phase with c = 8b+2.
The implied stock payment is applied separately. -/
namespace CollatzConjecture.Row314ExceptionalFullScan
open Row314GraphModularAvoid (Ray In disjoint disjoint_sound pull pull_sound)
open Row314EnvelopeFootprintBatch (Node)
open Row314EnvelopePaths (Edge Claim)
open Row314CheckedSegments (Segment ofList append)
open Row314CompFiveData
open Row314CompFiveGraph
open ThreeHeightSixGateCertificates (Form value)
open Row314CommonRank (parent)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 90000
set_option maxHeartbeats 48000000

def targets : List Ray :=
  [(611615331929666962,615585774066204672),
   (1449754860870319762,1459166279268040704),
   (3436455966507434194,3458764513820540928),
   (23196077773925153554,23346660468288651264),
   (54983295464118894226,55340232221128654848),
   (61856207397133679314,62257761248769736704),
   (92784311095700590354,93386641873154605056),
   (879732727425901884562,885443715538058477568),
   (879732727425902117266,885443715538058477568),
   (1319599091138854691026,1328165573307087716352),
   (3518930909703607540114,3541774862152233910272),
   (3518930909703608469970,3541774862152233910272),
   (3958797273416558492050,3984496719921263149056),
   (7037861819407215164818,7083549724304467820544),
   (7037861819407215073234,7083549724304467820544),
   (7037861819407215079954,7083549724304467820544),
   (7917594546833117070994,7968993439842526298112),
   (7037861819407215174034,7083549724304467820544)]

abbrev owners := Row314ExceptionalOwnerSieve.phases

def bad (i : ℕ) : List Ray :=
  (if i < 1960 then (if i < 798 then (if i < 220 then (if i < 107 then (if i < 81 then (if i < 37 then if i = 4 then [(97852166706631711,144115188075855872)] else if i = 27 then [(27996577603507725,36028797018963968)] else if i = 36 then [(55151370239711453,144115188075855872)] else [] else if i = 37 then [(23125772889521259,144115188075855872)] else if i = 50 then [(201637549720376045,576460752303423488)] else if i = 66 then [(136994563467975281,144115188075855872)] else []) else (if i < 97 then if i = 81 then [(104378449631340449,144115188075855872)] else if i = 87 then [(2498772283245022,4503599627370496), (68493456537260427,72057594037927936), (149406885273494337,576460752303423488)] else if i = 95 then [(9354425783502688,36028797018963968)] else [] else if i = 97 then [(1999986079517593,2251799813685248)] else if i = 102 then [(5966069386297620,18014398509481984)] else if i = 106 then [(11970868889458281,18014398509481984)] else [])) else (if i < 139 then (if i < 130 then if i = 107 then [(17975668392618942,18014398509481984)] else if i = 108 then [(128094739007306347,288230376151711744), (10666592424093833,36028797018963968)] else if i = 119 then [(467331394403435431,576460752303423488)] else [] else if i = 130 then [(11983778928412628,36028797018963968)] else if i = 134 then [(36002976941055273,36028797018963968)] else if i = 138 then [(39536499440831908,144115188075855872), (533754855574200277,576460752303423488), (47143058303800297,72057594037927936), (9785492934871247,36028797018963968), (393786033559214256,1152921504606846976)] else []) else (if i < 192 then if i = 139 then [(9883168561026173,144115188075855872), (215871148542682798,576460752303423488), (75902326527696777,1152921504606846976)] else if i = 158 then [(182857954840,549755813888)] else if i = 190 then [(12899145804983172,18014398509481984)] else [] else if i = 192 then [(493584648542226,72057594037927936), (393791133821517208,576460752303423488)] else if i = 217 then [(90735367295478335,144115188075855872)] else if i = 219 then [(19567373183944571,144115188075855872)] else []))) else (if i < 412 then (if i < 236 then (if i < 230 then if i = 220 then [(1775374656061130,144115188075855872)] else if i = 221 then [(128098564204033561,144115188075855872)] else if i = 227 then [(117423365087303496,144115188075855872)] else [] else if i = 230 then [(65826569356441517,144115188075855872)] else if i = 233 then [(13342086297548973,72057594037927936)] else if i = 234 then [(138773763320763625,144115188075855872)] else []) else (if i < 239 then if i = 236 then [(85397767737113302,144115188075855872)] else if i = 237 then [(49813770681346420,144115188075855872)] else if i = 238 then [(32021772153462979,144115188075855872)] else [] else if i = 239 then [(14229773625579538,144115188075855872)] else if i = 243 then [(142332163026340313,144115188075855872)] else if i = 331 then [(3447080177379691,4503599627370496)] else [])) else (if i < 730 then (if i < 724 then if i = 412 then [(2125776793211436,9007199254740992), (10573404962167232,18014398509481984), (376334516552122476,1152921504606846976), (1706221074452412238,9223372036854775808), (5003735790588157002,18446744073709551616)] else if i = 481 then [(8260826335225006,18014398509481984)] else if i = 722 then [(107936849336917137,144115188075855872)] else [] else if i = 724 then [(78679746245892637,144115188075855872)] else if i = 726 then [(82238145951469325,144115188075855872)] else if i = 727 then [(86586451103457008,144115188075855872)] else []) else (if i < 737 then if i = 730 then [(53770948306855820,144115188075855872)] else if i = 731 then [(5732552281570529,144115188075855872)] else if i = 732 then [(101809344332141110,144115188075855872)] else [] else (if i < 750 then if i = 737 then [(3871353959353426,18014398509481984)] else if i = 748 then [(8203875699150297,72057594037927936)] else [] else if i = 750 then [(56242271724435587,72057594037927936)] else if i = 780 then [(147590121479172649,2305843009213693952), (1373744966220863446,4611686018427387904)] else []))))) else (if i < 1050 then (if i < 898 then (if i < 890 then (if i < 814 then if i = 798 then [(77295924138168369,144115188075855872)] else if i = 812 then [(73935213305123719,144115188075855872)] else if i = 813 then [(45664854489325093,144115188075855872)] else [] else if i = 814 then [(86389612274642128,144115188075855872)] else if i = 888 then [(78283518457111402,144115188075855872)] else if i = 889 then [(30245122431826111,144115188075855872)] else []) else (if i < 895 then if i = 890 then [(36769705269100532,144115188075855872)] else if i = 892 then [(127508897761306081,144115188075855872)] else if i = 894 then [(111496099086210984,144115188075855872)] else [] else if i = 895 then [(63457703060925693,144115188075855872)] else if i = 896 then [(40920321548556176,144115188075855872)] else if i = 897 then [(88958717573841466,144115188075855872)] else [])) else (if i < 1040 then (if i < 930 then if i = 898 then [(58709769945288141,144115188075855872)] else if i = 899 then [(106748165970573431,144115188075855872)] else if i = 920 then [(74132052133938599,144115188075855872)] else [] else if i = 930 then [(111495249042493825,144115188075855872)] else if i = 931 then [(63456853017208534,144115188075855872)] else if i = 933 then [(47444054342113437,144115188075855872)] else []) else (if i < 1044 then if i = 1040 then [(80063568353616905,144115188075855872)] else if i = 1042 then [(112088315660089940,144115188075855872)] else if i = 1043 then [(64049919634804649,144115188075855872)] else [] else (if i < 1046 then if i = 1044 then [(16011523609519358,144115188075855872)] else if i = 1045 then [(112085765528938464,144115188075855872)] else [] else if i = 1046 then [(16008973478367882,144115188075855872)] else if i = 1049 then [(9390008934342526,72057594037927936)] else [])))) else (if i < 1789 then (if i < 1457 then (if i < 1177 then if i = 1050 then [(230636464540166,562949953421312)] else if i = 1060 then [(6911364903349328,9007199254740992), (5232651645993740,18014398509481984), (219810459451242256,1152921504606846976), (1903627123938417590,9223372036854775808), (2572799235490876074,18446744073709551616)] else if i = 1104 then [(18679685855914006,72057594037927936)] else [] else if i = 1177 then [(32593416414707170,2305843009213693952)] else if i = 1448 then [(21300869759862474,36028797018963968)] else if i = 1449 then [(31531268913395453,36028797018963968)] else []) else (if i < 1521 then if i = 1457 then [(2606050248367503,9007199254740992), (944268343055961039,1152921504606846976), (4579997910169944753,9223372036854775808), (7877512626305689517,18446744073709551616)] else if i = 1462 then [(3426283204505745,9007199254740992), (542493695508895057,1152921504606846976), (1754403551213556295,9223372036854775808), (9002489814495321755,18446744073709551616)] else if i = 1520 then [(3890617983959865,9007199254740992)] else [] else if i = 1521 then [(888218232379534,9007199254740992)] else if i = 1757 then [(25205012481440940,36028797018963968)] else if i = 1785 then [(17788173331156227,144115188075855872)] else [])) else (if i < 1803 then (if i < 1793 then if i = 1789 then [(87772584338649237,144115188075855872)] else if i = 1790 then [(98447783455379302,144115188075855872)] else if i = 1791 then [(141148579922299560,144115188075855872)] else [] else if i = 1793 then [(47444691874901306,72057594037927936)] else if i = 1795 then [(93308722813263466,144115188075855872)] else if i = 1802 then [(87176967589901646,144115188075855872)] else []) else (if i < 1828 then if i = 1803 then [(54263682911680888,72057594037927936)] else if i = 1809 then [(33800972006251323,144115188075855872)] else if i = 1827 then [(87772584338649237,144115188075855872)] else [] else (if i < 1850 then if i = 1828 then [(50409387430094011,144115188075855872)] else if i = 1829 then [(93110183897014269,144115188075855872)] else [] else if i = 1850 then [(119798181688839431,144115188075855872)] else if i = 1892 then [(1389940116292031,2251799813685248)] else [])))))) else (if i < 2887 then (if i < 2095 then (if i < 2032 then (if i < 1984 then (if i < 1977 then if i = 1960 then [(1167061985102586,2251799813685248)] else if i = 1965 then [(20114524013740955,36028797018963968), (144705704562300510,288230376151711744)] else if i = 1966 then [(87772584338649237,144115188075855872)] else [] else if i = 1977 then [(51002454047690126,144115188075855872)] else if i = 1979 then [(2964058022404835,144115188075855872)] else if i = 1981 then [(99040850072975416,144115188075855872)] else []) else (if i < 1987 then if i = 1984 then [(142334713157491789,144115188075855872)] else if i = 1985 then [(34989655372595029,144115188075855872)] else if i = 1986 then [(131066447423165610,144115188075855872)] else [] else if i = 1987 then [(2498772283245022,4503599627370496), (68493456537260427,72057594037927936), (149406885273494337,576460752303423488)] else if i = 2000 then [(114460582130474399,144115188075855872)] else if i = 2008 then [(1833724011608450,4503599627370496)] else [])) else (if i < 2082 then (if i < 2042 then if i = 2032 then [(133438713893550069,144115188075855872)] else if i = 2033 then [(123356581394416119,144115188075855872)] else if i = 2038 then [(33210455519806685,144115188075855872)] else [] else if i = 2042 then [(129287247570377266,144115188075855872)] else if i = 2044 then [(81248851545091975,144115188075855872)] else if i = 2046 then [(109716049189705481,144115188075855872)] else []) else (if i < 2091 then if i = 2082 then [(94293767001055023,144115188075855872)] else if i = 2083 then [(67605769209229861,144115188075855872)] else if i = 2084 then [(142332163026340313,144115188075855872)] else [] else if i = 2091 then [(53372170386923109,144115188075855872)] else if i = 2092 then [(21346573036732915,144115188075855872)] else if i = 2093 then [(5333774361637818,144115188075855872)] else []))) else (if i < 2200 then (if i < 2170 then (if i < 2145 then if i = 2095 then [(101410566412208399,144115188075855872)] else if i = 2096 then [(69384969062018205,144115188075855872)] else if i = 2114 then [(6917835473045600,144115188075855872), (68790627378846353,576460752303423488), (1081743309970707308,1152921504606846976)] else [] else if i = 2145 then [(53276513614596434,72057594037927936), (14228498560003800,576460752303423488)] else if i = 2167 then [(17788173331156227,144115188075855872)] else if i = 2168 then [(37359371711828012,144115188075855872)] else []) else (if i < 2178 then if i = 2170 then [(3554574508849474,144115188075855872)] else if i = 2173 then [(40917771417404700,144115188075855872)] else if i = 2177 then [(42696971270193044,144115188075855872)] else [] else if i = 2178 then [(10671373920002850,144115188075855872)] else if i = 2180 then [(122760964645668528,144115188075855872)] else if i = 2189 then [(46850987724517323,144115188075855872)] else [])) else (if i < 2734 then (if i < 2640 then if i = 2200 then [(4703020048952759,9007199254740992), (685156534469057527,1152921504606846976), (2015043092369347289,9223372036854775808), (5312557808505092053,18446744073709551616)] else if i = 2492 then [(3432080772214889,18014398509481984)] else if i = 2606 then [(45270326787978176,144115188075855872)] else [] else if i = 2640 then [(841413492531544,9007199254740992), (15832687395404116,18014398509481984), (587158549081215000,1152921504606846976), (8023651395558430430,9223372036854775808), (3704898737670417810,18446744073709551616)] else if i = 2643 then [(8965686362924834,9007199254740992), (680412001528288610,1152921504606846976), (5469063073249119300,9223372036854775808), (17989949826239639872,18446744073709551616)] else if i = 2647 then [(3500687323355854,18014398509481984)] else []) else (if i < 2839 then if i = 2734 then [(8407432240543123,9007199254740992), (7847861154757927,18014398509481984), (193464987649893331,1152921504606846976), (8440880573191264949,9223372036854775808), (11738395289327009713,18446744073709551616)] else if i = 2745 then [(1710758423781080,4503599627370496), (391477111534908920,576460752303423488), (1056420390485053801,4611686018427387904), (7316863766980314087,9223372036854775808)] else if i = 2796 then [(8394031447339615,9007199254740992), (6715318189984027,18014398509481984), (869811472336583967,1152921504606846976), (8318235659857994181,9223372036854775808), (18210779808265228473,18446744073709551616)] else [] else (if i < 2855 then if i = 2839 then [(34397545054180718,36028797018963968)] else if i = 2854 then [(1482776071978563472,2305843009213693952), (3955912109080372045,4611686018427387904)] else [] else if i = 2855 then [(2042615502490551,2251799813685248), (197130777401634407,288230376151711744)] else if i = 2864 then [(4088120905089095,9007199254740992), (509340463201103623,1152921504606846976), (3334147291250931149,9223372036854775808), (17462138707072470145,18446744073709551616)] else []))))) else (if i < 3825 then (if i < 3382 then (if i < 3248 then (if i < 3207 then if i = 2887 then [(8859533055835339,9007199254740992), (462504956887971595,1152921504606846976), (3325643073915992397,9223372036854775808), (4960516200238246793,18446744073709551616)] else if i = 2995 then [(7913210059213027,9007199254740992), (7353638973427831,18014398509481984), (1129719487961626403,1152921504606846976), (153763036648222213,9223372036854775808), (12674649789638742785,18446744073709551616)] else if i = 3009 then [(17297670091088700,36028797018963968)] else [] else if i = 3207 then [(3960675886998274281,9223372036854775808)] else if i = 3232 then [(11860694819134425,72057594037927936)] else if i = 3233 then [(25204693715047005,72057594037927936)] else []) else (if i < 3261 then if i = 3248 then [(522012217580103,1125899906842624)] else if i = 3252 then [(23721389638268850,144115188075855872)] else if i = 3260 then [(647112207229283,1125899906842624)] else [] else if i = 3261 then [(1022412176176824,1125899906842624)] else if i = 3345 then [(1772982229722476,4503599627370496)] else if i = 3381 then [(126319364351245217,144115188075855872)] else [])) else (if i < 3427 then (if i < 3391 then if i = 3382 then [(110306565676150120,144115188075855872)] else if i = 3383 then [(99631366559420055,144115188075855872)] else if i = 3384 then [(51592970534134764,144115188075855872)] else [] else if i = 3391 then [(133436163762398593,144115188075855872)] else if i = 3394 then [(558493931151019379,2305843009213693952)] else if i = 3408 then [(71562096791022102,144115188075855872), (277550076772678727,576460752303423488), (7111061616062555,72057594037927936), (137581254757692706,1152921504606846976)] else []) else (if i < 3482 then if i = 3427 then [(1571568262421530398,2305843009213693952)] else if i = 3474 then [(131656963909610249,144115188075855872)] else if i = 3477 then [(8892174067214506,144115188075855872)] else [] else (if i < 3823 then if i = 3482 then [(11562886444760629,72057594037927936)] else if i = 3815 then [(11860057286346556,144115188075855872)] else [] else if i = 3823 then [(41909615954933526,144115188075855872)] else if i = 3824 then [(137986408005504107,144115188075855872)] else [])))) else (if i < 4332 then (if i < 3993 then (if i < 3866 then if i = 3825 then [(89948011980218816,144115188075855872)] else if i = 3829 then [(7355620337730600,18014398509481984)] else if i = 3848 then [(14002908676620385,18014398509481984)] else [] else if i = 3866 then [(64047369503653173,144115188075855872)] else if i = 3882 then [(3835323845995338,4503599627370496)] else if i = 3921 then [(5816550910715623,9007199254740992), (398859630553428391,1152921504606846976), (5541440808861144653,9223372036854775808), (15433984957268378945,18446744073709551616)] else []) else (if i < 4179 then if i = 3993 then [(3418649576027538,4503599627370496), (900579689994156,9007199254740992), (178652103322011058,576460752303423488), (3857298604659621035,4611686018427387904), (4861056771988308761,9223372036854775808)] else if i = 4041 then [(4201140138285377359,9223372036854775808)] else if i = 4168 then [(6328780745188336,9007199254740992)] else [] else if i = 4179 then [(210126070581561,562949953421312), (64545642766333437,72057594037927936)] else if i = 4238 then [(11070364350864851,72057594037927936)] else if i = 4250 then [(146712248632561,1125899906842624)] else [])) else (if i < 4687 then (if i < 4406 then if i = 4332 then [(46255370975769732,144115188075855872)] else if i = 4334 then [(74722568620383238,144115188075855872)] else if i = 4351 then [(1770838645933824937,2305843009213693952)] else [] else if i = 4406 then [(8301657580769867,144115188075855872)] else if i = 4411 then [(88958717573841466,144115188075855872), (3334565275205439,18014398509481984)] else if i = 4575 then [(7824813058908837023,9223372036854775808)] else []) else (if i < 4778 then if i = 4687 then [(149485288578754327,576460752303423488), (1859023370368662147,2305843009213693952), (1348429861679641493,4611686018427387904), (3876534340718211367,4611686018427387904)] else if i = 4750 then [(2046896893375605,2251799813685248)] else if i = 4777 then [(1427064334935137,2251799813685248)] else [] else (if i < 4815 then if i = 4778 then [(588843892653941,9007199254740992), (93208388531620789,1152921504606846976), (6261785863467409415,9223372036854775808), (11752271963512923171,18446744073709551616)] else if i = 4787 then [(3064137678447350,4503599627370496)] else [] else if i = 4815 then [(78280968325959926,144115188075855872)] else if i = 4822 then [(58119253458843502,144115188075855872)] else [])))))))

def lookup (i : ℕ) : List Ray :=
  (if i < 112018 then (if i < 64914 then (if i < 41170 then if i = 2514 then [(3518930909703608469970,3541774862152233910272)] else if i = 31506 then [(23196077773925153554,23346660468288651264)] else [] else if i = 41170 then [(1319599091138854691026,1328165573307087716352)] else if i = 47506 then [(3958797273416558492050,3984496719921263149056)] else []) else (if i < 74130 then if i = 64914 then [(7037861819407215164818,7083549724304467820544)] else if i = 65938 then [(879732727425902117266,885443715538058477568)] else [] else if i = 74130 then [(7037861819407215174034,7083549724304467820544)] else if i = 95378 then [(879732727425901884562,885443715538058477568)] else if i = 102162 then [(92784311095700590354,93386641873154605056)] else [])) else (if i < 181906 then (if i < 147090 then if i = 112018 then [(611615331929666962,615585774066204672)] else if i = 121234 then [(3518930909703607540114,3541774862152233910272)] else [] else if i = 147090 then [(1449754860870319762,1459166279268040704)] else if i = 164050 then [(3436455966507434194,3458764513820540928)] else []) else (if i < 212626 then if i = 181906 then [(7917594546833117070994,7968993439842526298112)] else if i = 195282 then [(61856207397133679314,62257761248769736704)] else [] else if i = 212626 then [(54983295464118894226,55340232221128654848)] else if i = 235474 then [(7037861819407215073234,7083549724304467820544)] else if i = 242194 then [(7037861819407215079954,7083549724304467820544)] else [])))

theorem targetIndex :
    targets.all (fun t => decide (262144 ∣ t.2 ∧ t ∈ lookup (t.1 % 262144))) = true := by
  decide +kernel

def relevant (f : Form) : List Ray :=
  if 262144 ∣ f.slope then lookup (f.constant % 262144) else targets

theorem relevant_mem {t : Ray} {f : Form} {u : ℕ}
    (mem : t ∈ targets) (inside : In t (value f u)) : t ∈ relevant f := by
  unfold relevant
  split
  · rename_i dv
    obtain ⟨divT,tag⟩ : 262144 ∣ t.2 ∧ t ∈ lookup (t.1 % 262144) :=
      of_decide_eq_true (List.all_eq_true.mp targetIndex t mem)
    have seed : Nat.ModEq 262144 (f.slope * u) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dv _)
    have eq : Nat.ModEq 262144 (value f u) f.constant := by
      simpa only [value,Nat.add_zero] using seed.add_left f.constant
    have same : f.constant % 262144 = t.1 % 262144 :=
      eq.symm.trans ((show Nat.ModEq t.2 (value f u) t.1 from inside).of_dvd divT)
    rw [same]
    exact tag
  · exact mem

abbrev special := Row314ExceptionalMiddleOwner.phase

def Result (b c : ℕ) : Prop :=
  (∃ p ∈ owners, In p b) ∨ (In special b ∧ c = 8*b + 2)

def projects (f g : Form) (r : Ray) : Bool :=
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  disjoint a d (2098,2304) ||
    (owners.any (fun p => decide (In p a ∧ p.2 ∣ d)) ||
      decide (In special a ∧ special.2 ∣ d ∧ g.constant = 8*f.constant + 2 ∧
        g.slope = 8*f.slope))

def ownerCheck (i : ℕ) (g : Form) : Bool :=
  (bad i).all fun r =>
    match header i with
    | none => false
    | some q => projects q.form g r

def edgeCheck (i : ℕ) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => (relevant e.gate.form).all fun t =>
      disjoint e.gate.form.constant e.gate.form.slope t ||
        (pull e.gate.form.constant e.gate.form.slope t (bad i) && ownerCheck i e.gate.form)
  | some k =>
    if n.deps.all (fun j => (bad j).isEmpty) then true else
      match (n.claims header)[k]? with
      | none => false
      | some d => n.deps.all (fun j =>
        match header j with
        | none => true
        | some q =>
          if q.form = d.form ∧ q.fee = d.fee then
            (bad j).all (fun r => disjoint (offset d.form e.gate.form)
              (stride d.form e.gate.form) r)
          else true)

def nodeCheck (i : ℕ) (n : Node) : Bool := n.edges.all (edgeCheck i n)

-- The same ordered segment assembly as Row314DirectFullAudit, with a new node check.
def chunk : ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => nodeCheck start n && chunk (start+1) ns

def Checks {start count : ℕ} (segment : Segment header start count) : Prop :=
  ∀ k n, segment.get k = some n → nodeCheck (start+k) n = true

theorem get_checked {start : ℕ} {ns : List Node} (ok : chunk start ns = true)
    {k : ℕ} {n : Node} (hit : ns[k]? = some n) : nodeCheck (start+k) n=true := by
  induction ns generalizing start k with
  | nil => simp at hit
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases k with
    | zero =>
      have eq : a=n := Option.some.inj hit
      simpa only [Nat.add_zero,eq] using head
    | succ k =>
      have next := ih tail (show rest[k]?=some n from hit)
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using next

theorem ofList_checks {start : ℕ} {ns : List Node}
    {ok : Row314EnvelopeFootprintBatch.check header start ns=true}
    (audit : chunk start ns=true) : Checks (ofList ok) := by
  intro k n hit
  exact get_checked audit (show ns[k]?=some n from hit)

theorem append_checks {start a b : ℕ}
    {left : Segment header start a} {right : Segment header (start+a) b}
    (lo : Checks left) (hi : Checks right) : Checks (append left right) := by
  intro k n hit
  change (if k<a then left.get k else right.get (k-a))=some n at hit
  split at hit
  · exact lo _ _ hit
  · have eq : start+a+(k-a)=start+k := by omega
    exact eq ▸ hi _ _ hit

-- BEGIN checked graph segments
theorem part0_audit : Checks part0 := by
  change Checks ((append (append (append (append (ofList valid0) (append (ofList valid1) (ofList valid2))) (append (ofList valid3) (append (ofList valid4) (ofList valid5)))) (append (append (ofList valid6) (append (ofList valid7) (ofList valid8))) (append (ofList valid9) (append (ofList valid10) (ofList valid11))))) (append (append (append (ofList valid12) (append (ofList valid13) (ofList valid14))) (append (ofList valid15) (append (ofList valid16) (ofList valid17)))) (append (append (ofList valid18) (append (ofList valid19) (ofList valid20))) (append (ofList valid21) (append (ofList valid22) (ofList valid23)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part1_audit : Checks part1 := by
  change Checks ((append (append (append (append (ofList valid24) (append (ofList valid25) (ofList valid26))) (append (ofList valid27) (append (ofList valid28) (ofList valid29)))) (append (append (ofList valid30) (append (ofList valid31) (ofList valid32))) (append (ofList valid33) (append (ofList valid34) (ofList valid35))))) (append (append (append (ofList valid36) (append (ofList valid37) (ofList valid38))) (append (ofList valid39) (append (ofList valid40) (ofList valid41)))) (append (append (ofList valid42) (append (ofList valid43) (ofList valid44))) (append (ofList valid45) (append (ofList valid46) (ofList valid47)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part2_audit : Checks part2 := by
  change Checks ((append (append (append (append (ofList valid48) (append (ofList valid49) (ofList valid50))) (append (ofList valid51) (append (ofList valid52) (ofList valid53)))) (append (append (ofList valid54) (append (ofList valid55) (ofList valid56))) (append (ofList valid57) (append (ofList valid58) (ofList valid59))))) (append (append (append (ofList valid60) (append (ofList valid61) (ofList valid62))) (append (ofList valid63) (append (ofList valid64) (ofList valid65)))) (append (append (ofList valid66) (append (ofList valid67) (ofList valid68))) (append (ofList valid69) (append (ofList valid70) (ofList valid71)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part3_audit : Checks part3 := by
  change Checks ((append (append (append (append (ofList valid72) (append (ofList valid73) (ofList valid74))) (append (ofList valid75) (append (ofList valid76) (ofList valid77)))) (append (append (ofList valid78) (append (ofList valid79) (ofList valid80))) (append (ofList valid81) (append (ofList valid82) (ofList valid83))))) (append (append (append (ofList valid84) (append (ofList valid85) (ofList valid86))) (append (ofList valid87) (append (ofList valid88) (ofList valid89)))) (append (append (ofList valid90) (append (ofList valid91) (ofList valid92))) (append (ofList valid93) (append (ofList valid94) (ofList valid95)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part4_audit : Checks part4 := by
  change Checks ((append (append (append (append (ofList valid96) (append (ofList valid97) (ofList valid98))) (append (ofList valid99) (append (ofList valid100) (ofList valid101)))) (append (append (ofList valid102) (append (ofList valid103) (ofList valid104))) (append (ofList valid105) (append (ofList valid106) (ofList valid107))))) (append (append (append (ofList valid108) (append (ofList valid109) (ofList valid110))) (append (ofList valid111) (append (ofList valid112) (ofList valid113)))) (append (append (ofList valid114) (append (ofList valid115) (ofList valid116))) (append (ofList valid117) (append (ofList valid118) (ofList valid119)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part5_audit : Checks part5 := by
  change Checks ((append (append (append (append (ofList valid120) (append (ofList valid121) (ofList valid122))) (append (ofList valid123) (append (ofList valid124) (ofList valid125)))) (append (append (ofList valid126) (append (ofList valid127) (ofList valid128))) (append (ofList valid129) (append (ofList valid130) (ofList valid131))))) (append (append (append (ofList valid132) (append (ofList valid133) (ofList valid134))) (append (ofList valid135) (append (ofList valid136) (ofList valid137)))) (append (append (ofList valid138) (append (ofList valid139) (ofList valid140))) (append (ofList valid141) (append (ofList valid142) (ofList valid143)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part6_audit : Checks part6 := by
  change Checks ((append (append (append (append (ofList valid144) (append (ofList valid145) (ofList valid146))) (append (ofList valid147) (append (ofList valid148) (ofList valid149)))) (append (append (ofList valid150) (append (ofList valid151) (ofList valid152))) (append (ofList valid153) (append (ofList valid154) (ofList valid155))))) (append (append (append (ofList valid156) (append (ofList valid157) (ofList valid158))) (append (ofList valid159) (append (ofList valid160) (ofList valid161)))) (append (append (ofList valid162) (append (ofList valid163) (ofList valid164))) (append (ofList valid165) (append (ofList valid166) (ofList valid167)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem part7_audit : Checks part7 := by
  change Checks ((append (append (append (append (ofList valid168) (append (ofList valid169) (ofList valid170))) (append (ofList valid171) (append (ofList valid172) (ofList valid173)))) (append (append (ofList valid174) (append (ofList valid175) (ofList valid176))) (append (ofList valid177) (append (ofList valid178) (ofList valid179))))) (append (append (append (ofList valid180) (append (ofList valid181) (ofList valid182))) (append (ofList valid183) (append (ofList valid184) (ofList valid185)))) (append (append (ofList valid186) (append (ofList valid187) (ofList valid188))) (append (ofList valid189) (append (ofList valid190) (ofList valid191)))))))
  repeat' apply append_checks
  all_goals apply ofList_checks
  all_goals decide +kernel

theorem extend {p : Ray} {a d : ℕ} (seed : In p a) (step : p.2 ∣ d) (v : ℕ) :
    In p (a + d*v) := by
  have zero : Nat.ModEq p.2 (d*v) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left step _)
  have same : Nat.ModEq p.2 (a + d*v) a := by
    simpa only [Nat.add_zero] using zero.add_left a
  exact same.trans (show Nat.ModEq p.2 a p.1 from seed)

theorem project {f g : Form} {r : Ray} {u : ℕ} (ok : projects f g r = true)
    (phase : In r u) (five : In (2098,2304) (value f u)) :
    Result (value f u) (value g u) := by
  let a := value f (r.1 % r.2)
  let d := f.slope * r.2
  have splitValue : value f u = a + d * (u / r.2) := by
    have e : u = r.1 % r.2 + r.2 * (u / r.2) := by
      rw [← (show u % r.2 = r.1 % r.2 from phase), Nat.mod_add_div]
    change f.constant + f.slope * u = f.constant + f.slope * (r.1 % r.2) +
      f.slope * r.2 * (u / r.2)
    rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, ← e]
  rw [splitValue] at five
  rcases Bool.or_eq_true_iff.mp ok with miss|contained
  · exact (disjoint_sound miss _ five).elim
  rcases Bool.or_eq_true_iff.mp contained with normal|rare
  · obtain ⟨p,mem,yes⟩ := List.any_eq_true.mp normal
    obtain ⟨seed,step⟩ : In p a ∧ p.2 ∣ d := of_decide_eq_true yes
    refine Or.inl ⟨p,mem,?_⟩
    rw [splitValue]
    exact extend seed step _
  · obtain ⟨seed,step,base,rate⟩ : In special a ∧ special.2 ∣ d ∧
        g.constant = 8*f.constant + 2 ∧ g.slope = 8*f.slope := of_decide_eq_true rare
    refine Or.inr ⟨?_,?_⟩
    · rw [splitValue]
      exact extend seed step _
    · unfold value
      rw [base,rate]
      ring

theorem backward (audit : ∀ i n, book.get i = some n → nodeCheck i n=true) {i u c : ℕ} (term : Used i u c) {t : Ray}
    (memT : t ∈ targets) : In t c →
    (∃ r ∈ bad i, In r u) ∧ ∀ q : Claim, header i = some q →
      In (2098,2304) (value q.form u) → Result (value q.form u) c := by
  induction term with
  | primitive hit mem bare =>
    intro inside
    have eok := List.all_eq_true.mp (audit _ _ hit) _ mem
    simp only [edgeCheck,bare] at eok
    have checked := List.all_eq_true.mp eok t (relevant_mem memT inside)
    rcases Bool.or_eq_true_iff.mp checked with miss|yes
    · exact (disjoint_sound miss _ inside).elim
    obtain ⟨pulled,ownersOk⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨r,rm,phase⟩ := pull_sound pulled inside
    refine ⟨⟨r,rm,phase⟩,?_⟩
    intro q hdr five
    have ok := List.all_eq_true.mp ownersOk r rm
    simp only [hdr] at ok
    exact project ok phase five
  | via hit mem ref dep member index _ ih =>
    intro target
    obtain ⟨⟨r,hr,pulled⟩,_⟩ := ih target
    have eok := List.all_eq_true.mp (audit _ _ hit) _ mem
    simp only [edgeCheck,ref] at eok
    split at eok
    · rename_i empty
      have z := List.isEmpty_iff.mp (List.all_eq_true.mp empty _ member)
      rw [z] at hr
      contradiction
    · simp only [dep] at eok
      have child := List.all_eq_true.mp eok _ member
      simp only [index,eq_self,true_and,ite_true] at child
      exact (disjoint_sound (List.all_eq_true.mp child _ hr) _ pulled).elim

theorem discounted_owner_of (audit : ∀ i n, book.get i = some n → nodeCheck i n=true)
    {c : ℕ} {t : Ray} (memT : t ∈ targets) (target : In t c)
    (discount : Row314BatchPointed.Discounted c) :
    ∃ h, Row314BatchPointed.Residual h ∧ Row314TwoFamilyIndependentPointed.Keep (parent h) ∧
      Result (parent h) c := by
  obtain ⟨_,h,_,res,five,⟨⟨i,d,z⟩,chosen,used,_⟩,_⟩ := discount
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  have phys : value d.form z = parent h := addr.trans (by unfold parent; omega)
  have held : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩ | ⟨_,held⟩
    · omega
    · exact held
  have idx : In (2098,2304) (value d.form z) := by
    rw [phys]
    change (82 + 288*h) % 2304 = 2098 % 2304
    omega
  refine ⟨h,res,held,?_⟩
  rw [← phys]
  exact (backward audit used memT target).2 d hdr idx

#print axioms discounted_owner_of
end CollatzConjecture.Row314ExceptionalFullScan
