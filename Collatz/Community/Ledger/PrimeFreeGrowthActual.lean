import Collatz.Community.Ledger.PadePrimeFreeCertificate
import Collatz.Community.Ledger.PadeMasterWitness
import Collatz.Community.Ledger.CompleteRunNormalization
import Collatz.Community.Ledger.RowFreeWeakGrowth

/-!
# Complete actual-cycle prime-free Growth and its verified-only94 consequence

This module belongs to existing Cycle Arithmetic integration m-d25729afe550.
It checks the entire finite closed-box forest, supplies actual positive integer
master inputs, chooses one endpoint state consistently across adjacent runs,
and applies the finite matrix/path bound. No Growth, prime-saving, coefficient,
row, tree, normalized-domain or heavy-count-cap hypothesis is left in Growth.

Credits: source277 and its certificate authors; the existing exact cofactor,
contact/remainder/nonvanishing authors; the physical complete-run normalization
author; exact numerical/log-bound authors; forward corner propagation and closed
coverage/matrix authors. The exact delegated PrimeFreeActualPath body bf11a189
is included with its author's explicit permission, preserving its full credit.
The independently derived interval/memo/forest soundness and actual-input/main
integration proofs are the current m-d257 integration contribution. No new route.
-/

/-! Component: PrimeFreeForestData (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestData
open PadeBoxCoverage PrimeFreeLeafSemantics
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def nodes : Array Node := #[
(21,0,0),
(27,0,0),
(0,0,0),
(12,1,2),
(33,0,0),
(12,4,2),
(10,3,5),
(39,0,0),
(45,0,0),
(12,8,2),
(10,7,9),
(13,6,10),
(12,11,2),
(51,0,0),
(12,13,2),
(13,12,14),
(12,0,15),
(57,0,0),
(63,0,0),
(12,18,2),
(69,0,0),
(12,20,2),
(13,19,21),
(12,17,22),
(13,16,23),
(12,24,2),
(75,0,0),
(12,26,2),
(13,25,27),
(12,28,2),
(12,29,2),
(81,0,0),
(87,0,0),
(12,32,2),
(99,0,0),
(12,34,2),
(10,33,35),
(105,0,0),
(12,37,2),
(111,0,0),
(12,39,2),
(10,38,40),
(13,36,41),
(12,31,42),
(117,0,0),
(13,43,44),
(12,45,2),
(123,0,0),
(12,47,2),
(13,46,48),
(12,49,2),
(129,0,0),
(12,51,2),
(135,0,0),
(13,52,53),
(12,54,2),
(13,50,55),
(12,56,2),
(12,57,2),
(141,0,0),
(12,59,2),
(153,0,0),
(12,61,2),
(13,60,62),
(12,63,2),
(158,0,0),
(12,65,2),
(165,0,0),
(13,66,67),
(12,68,2),
(13,64,69),
(12,70,2),
(171,0,0),
(12,72,2),
(176,0,0),
(12,74,2),
(13,73,75),
(12,76,2),
(13,71,77),
(12,78,2),
(12,79,2),
(183,0,0),
(12,81,2),
(189,0,0),
(12,83,2),
(13,82,84),
(12,85,2),
(194,0,0),
(12,87,2),
(201,0,0),
(13,88,89),
(12,90,2),
(13,86,91),
(12,92,2),
(207,0,0),
(12,94,2),
(212,0,0),
(12,96,2),
(13,95,97),
(12,98,2),
(13,93,99),
(12,100,2),
(12,101,2),
(218,0,0),
(12,103,2),
(224,0,0),
(12,105,2),
(10,104,106),
(230,0,0),
(12,108,2),
(236,0,0),
(12,110,2),
(10,109,111),
(13,107,112),
(12,113,2),
(242,0,0),
(12,115,2),
(248,0,0),
(12,117,2),
(10,116,118),
(254,0,0),
(13,119,120),
(12,121,2),
(13,114,122),
(12,123,2),
(260,0,0),
(12,125,2),
(266,0,0),
(12,127,2),
(13,126,128),
(12,129,2),
(13,124,130),
(12,131,2),
(272,0,0),
(12,133,2),
(278,0,0),
(12,135,2),
(13,134,136),
(12,137,2),
(284,0,0),
(12,139,2),
(13,138,140),
(12,141,2),
(13,132,142),
(12,143,2),
(12,144,2),
(297,0,0),
(303,0,0),
(12,147,2),
(10,148,2),
(309,0,0),
(12,150,2),
(10,151,2),
(13,149,152),
(12,153,2),
(315,0,0),
(12,155,2),
(10,156,2),
(321,0,0),
(10,158,2),
(13,157,159),
(12,160,2),
(13,154,161),
(12,146,162),
(327,0,0),
(333,0,0),
(12,165,2),
(339,0,0),
(12,167,2),
(13,166,168),
(12,164,169),
(13,163,170),
(12,171,2),
(345,0,0),
(351,0,0),
(12,174,2),
(357,0,0),
(13,175,176),
(12,173,177),
(363,0,0),
(13,178,179),
(12,180,2),
(13,172,181),
(12,182,2),
(12,183,2),
(369,0,0),
(375,0,0),
(12,186,2),
(387,0,0),
(12,188,2),
(10,187,189),
(393,0,0),
(12,191,2),
(399,0,0),
(12,193,2),
(10,192,194),
(13,190,195),
(12,185,196),
(405,0,0),
(13,197,198),
(12,199,2),
(411,0,0),
(12,201,2),
(13,200,202),
(12,203,2),
(417,0,0),
(12,205,2),
(423,0,0),
(13,206,207),
(12,208,2),
(13,204,209),
(12,210,2),
(12,211,2),
(429,0,0),
(12,213,2),
(441,0,0),
(12,215,2),
(13,214,216),
(12,217,2),
(446,0,0),
(12,219,2),
(453,0,0),
(13,220,221),
(12,222,2),
(13,218,223),
(12,224,2),
(459,0,0),
(12,226,2),
(464,0,0),
(12,228,2),
(13,227,229),
(12,230,2),
(13,225,231),
(12,232,2),
(12,233,2),
(471,0,0),
(12,235,2),
(477,0,0),
(12,237,2),
(13,236,238),
(12,239,2),
(482,0,0),
(12,241,2),
(489,0,0),
(13,242,243),
(12,244,2),
(13,240,245),
(12,246,2),
(495,0,0),
(12,248,2),
(500,0,0),
(12,250,2),
(13,249,251),
(12,252,2),
(13,247,253),
(12,254,2),
(12,255,2),
(506,0,0),
(12,257,2),
(512,0,0),
(12,259,2),
(10,258,260),
(518,0,0),
(12,262,2),
(524,0,0),
(12,264,2),
(10,263,265),
(13,261,266),
(12,267,2),
(530,0,0),
(12,269,2),
(536,0,0),
(12,271,2),
(10,270,272),
(542,0,0),
(13,273,274),
(12,275,2),
(13,268,276),
(12,277,2),
(548,0,0),
(12,279,2),
(554,0,0),
(12,281,2),
(13,280,282),
(12,283,2),
(13,278,284),
(12,285,2),
(560,0,0),
(12,287,2),
(566,0,0),
(12,289,2),
(13,288,290),
(12,291,2),
(572,0,0),
(12,293,2),
(13,292,294),
(12,295,2),
(13,286,296),
(12,297,2),
(12,298,2),
(578,0,0),
(12,300,2),
(584,0,0),
(12,302,2),
(10,301,303),
(590,0,0),
(12,305,2),
(596,0,0),
(12,307,2),
(10,306,308),
(13,304,309),
(12,310,2),
(602,0,0),
(12,312,2),
(608,0,0),
(12,314,2),
(10,313,315),
(614,0,0),
(12,317,2),
(620,0,0),
(12,319,2),
(10,318,320),
(13,316,321),
(12,322,2),
(13,311,323),
(12,324,2),
(626,0,0),
(12,326,2),
(632,0,0),
(12,328,2),
(10,327,329),
(638,0,0),
(12,331,2),
(644,0,0),
(10,332,333),
(13,330,334),
(12,335,2),
(650,0,0),
(12,337,2),
(656,0,0),
(10,338,339),
(662,0,0),
(12,341,2),
(668,0,0),
(10,342,343),
(13,340,344),
(12,345,2),
(13,336,346),
(12,347,2),
(13,325,348),
(12,349,2),
(674,0,0),
(12,351,2),
(680,0,0),
(12,353,2),
(13,352,354),
(12,355,2),
(686,0,0),
(12,357,2),
(692,0,0),
(13,358,359),
(12,360,2),
(13,356,361),
(12,362,2),
(13,350,363),
(12,364,2),
(12,365,2),
(699,0,0),
(705,0,0),
(12,368,2),
(717,0,0),
(12,370,2),
(10,369,371),
(723,0,0),
(729,0,0),
(12,374,2),
(10,373,375),
(13,372,376),
(12,367,377),
(735,0,0),
(13,378,379),
(12,380,2),
(741,0,0),
(12,382,2),
(13,381,383),
(12,384,2),
(747,0,0),
(12,386,2),
(753,0,0),
(13,387,388),
(12,389,2),
(13,385,390),
(12,391,2),
(12,392,2),
(759,0,0),
(765,0,0),
(12,395,2),
(771,0,0),
(12,397,2),
(10,396,398),
(777,0,0),
(12,400,2),
(783,0,0),
(12,402,2),
(10,401,403),
(13,399,404),
(12,394,405),
(789,0,0),
(13,406,407),
(12,408,2),
(795,0,0),
(12,410,2),
(13,409,411),
(12,412,2),
(801,0,0),
(12,414,2),
(807,0,0),
(13,415,416),
(12,417,2),
(13,413,418),
(12,419,2),
(12,420,2),
(813,0,0),
(12,422,2),
(825,0,0),
(12,424,2),
(13,423,425),
(12,426,2),
(831,0,0),
(12,428,2),
(837,0,0),
(12,430,2),
(13,429,431),
(12,432,2),
(13,427,433),
(12,434,2),
(843,0,0),
(12,436,2),
(849,0,0),
(12,438,2),
(13,437,439),
(12,440,2),
(13,435,441),
(12,442,2),
(12,443,2),
(855,0,0),
(12,445,2),
(861,0,0),
(12,447,2),
(13,446,448),
(12,449,2),
(867,0,0),
(12,451,2),
(873,0,0),
(13,452,453),
(12,454,2),
(13,450,455),
(12,456,2),
(879,0,0),
(12,458,2),
(885,0,0),
(12,460,2),
(13,459,461),
(12,462,2),
(13,457,463),
(12,464,2),
(12,465,2),
(890,0,0),
(12,467,2),
(10,468,2),
(896,0,0),
(12,470,2),
(10,471,2),
(13,469,472),
(12,473,2),
(902,0,0),
(12,475,2),
(10,476,2),
(908,0,0),
(10,478,2),
(13,477,479),
(12,480,2),
(13,474,481),
(12,482,2),
(914,0,0),
(10,484,2),
(920,0,0),
(10,486,2),
(13,485,487),
(12,488,2),
(926,0,0),
(10,490,2),
(932,0,0),
(10,492,2),
(13,491,493),
(12,494,2),
(13,489,495),
(12,496,2),
(13,483,497),
(12,498,2),
(938,0,0),
(10,500,2),
(944,0,0),
(10,502,2),
(13,501,503),
(12,504,2),
(950,0,0),
(10,506,2),
(956,0,0),
(10,508,2),
(13,507,509),
(12,510,2),
(13,505,511),
(12,512,2),
(962,0,0),
(10,514,2),
(968,0,0),
(10,516,2),
(13,515,517),
(12,518,2),
(974,0,0),
(10,520,2),
(980,0,0),
(10,522,2),
(13,521,523),
(12,524,2),
(13,519,525),
(12,526,2),
(13,513,527),
(12,528,2),
(13,499,529),
(12,530,2),
(12,531,2),
(986,0,0),
(12,533,2),
(10,534,2),
(992,0,0),
(12,536,2),
(10,537,2),
(13,535,538),
(12,539,2),
(998,0,0),
(12,541,2),
(10,542,2),
(1004,0,0),
(10,544,2),
(13,543,545),
(12,546,2),
(13,540,547),
(12,548,2),
(1010,0,0),
(10,550,2),
(1016,0,0),
(10,552,2),
(13,551,553),
(12,554,2),
(1022,0,0),
(10,556,2),
(1028,0,0),
(10,558,2),
(13,557,559),
(12,560,2),
(13,555,561),
(12,562,2),
(13,549,563),
(12,564,2),
(1034,0,0),
(10,566,2),
(1040,0,0),
(10,568,2),
(13,567,569),
(12,570,2),
(1046,0,0),
(10,572,2),
(1052,0,0),
(10,574,2),
(13,573,575),
(12,576,2),
(13,571,577),
(12,578,2),
(1058,0,0),
(10,580,2),
(1064,0,0),
(10,582,2),
(13,581,583),
(12,584,2),
(1070,0,0),
(10,586,2),
(1076,0,0),
(10,588,2),
(13,587,589),
(12,590,2),
(13,585,591),
(12,592,2),
(13,579,593),
(12,594,2),
(13,565,595),
(12,596,2),
(12,597,2),
(1083,0,0),
(1089,0,0),
(12,600,2),
(1101,0,0),
(12,602,2),
(10,601,603),
(1107,0,0),
(12,605,2),
(1113,0,0),
(12,607,2),
(10,606,608),
(13,604,609),
(12,599,610),
(1119,0,0),
(1125,0,0),
(12,613,2),
(1131,0,0),
(12,615,2),
(10,614,616),
(1137,0,0),
(12,618,2),
(1143,0,0),
(12,620,2),
(10,619,621),
(13,617,622),
(12,612,623),
(13,611,624),
(12,625,2),
(1149,0,0),
(1155,0,0),
(1161,0,0),
(12,629,2),
(10,628,630),
(1167,0,0),
(13,631,632),
(12,627,633),
(1173,0,0),
(13,634,635),
(12,636,2),
(13,626,637),
(12,638,2),
(1179,0,0),
(12,640,2),
(1185,0,0),
(12,642,2),
(13,641,643),
(12,644,2),
(13,639,645),
(12,646,2),
(12,647,2),
(1191,0,0),
(1197,0,0),
(12,650,2),
(1203,0,0),
(12,652,2),
(10,651,653),
(1209,0,0),
(12,655,2),
(1215,0,0),
(12,657,2),
(10,656,658),
(13,654,659),
(12,649,660),
(1221,0,0),
(13,661,662),
(12,663,2),
(1227,0,0),
(12,665,2),
(13,664,666),
(12,667,2),
(1233,0,0),
(12,669,2),
(1239,0,0),
(13,670,671),
(12,672,2),
(13,668,673),
(12,674,2),
(12,675,2),
(1245,0,0),
(1251,0,0),
(1257,0,0),
(1263,0,0),
(11,679,680),
(12,678,681),
(10,677,682),
(1269,0,0),
(13,683,684),
(12,685,2),
(1281,0,0),
(12,687,2),
(13,686,688),
(12,689,2),
(1287,0,0),
(12,691,2),
(1293,0,0),
(12,693,2),
(13,692,694),
(12,695,2),
(13,690,696),
(12,697,2),
(1299,0,0),
(12,699,2),
(1305,0,0),
(12,701,2),
(13,700,702),
(12,703,2),
(1311,0,0),
(12,705,2),
(13,704,706),
(12,707,2),
(13,698,708),
(12,709,2),
(12,710,2),
(1317,0,0),
(12,712,2),
(1323,0,0),
(12,714,2),
(13,713,715),
(12,716,2),
(1329,0,0),
(12,718,2),
(1335,0,0),
(12,720,2),
(13,719,721),
(12,722,2),
(13,717,723),
(12,724,2),
(1341,0,0),
(12,726,2),
(1347,0,0),
(12,728,2),
(13,727,729),
(12,730,2),
(13,725,731),
(12,732,2),
(12,733,2),
(1353,0,0),
(1359,0,0),
(1365,0,0),
(11,736,737),
(12,738,2),
(10,739,2),
(1383,0,0),
(1389,0,0),
(11,741,742),
(12,743,2),
(10,744,2),
(13,740,745),
(12,735,746),
(1395,0,0),
(1401,0,0),
(12,749,2),
(10,750,2),
(1407,0,0),
(12,752,2),
(10,753,2),
(13,751,754),
(12,748,755),
(13,747,756),
(12,757,2),
(1413,0,0),
(1419,0,0),
(12,760,2),
(10,761,2),
(1425,0,0),
(12,763,2),
(10,764,2),
(13,762,765),
(12,759,766),
(1431,0,0),
(1437,0,0),
(12,769,2),
(10,770,2),
(1443,0,0),
(10,772,2),
(13,771,773),
(12,768,774),
(13,767,775),
(12,776,2),
(13,758,777),
(12,778,2),
(1449,0,0),
(1455,0,0),
(10,781,2),
(1461,0,0),
(13,782,783),
(12,780,784),
(1467,0,0),
(13,785,786),
(12,787,2),
(1473,0,0),
(12,789,2),
(13,788,790),
(12,791,2),
(13,779,792),
(12,793,2),
(12,794,2),
(1479,0,0),
(1485,0,0),
(12,797,2),
(1491,0,0),
(12,799,2),
(10,798,800),
(1497,0,0),
(12,802,2),
(1503,0,0),
(12,804,2),
(10,803,805),
(13,801,806),
(12,796,807),
(1509,0,0),
(1515,0,0),
(12,810,2),
(1521,0,0),
(12,812,2),
(10,811,813),
(1527,0,0),
(1533,0,0),
(12,816,2),
(10,815,817),
(13,814,818),
(12,809,819),
(13,808,820),
(12,821,2),
(1539,0,0),
(12,823,2),
(13,822,824),
(12,825,2),
(1545,0,0),
(12,827,2),
(1551,0,0),
(12,829,2),
(13,828,830),
(12,831,2),
(13,826,832),
(12,833,2),
(12,834,2),
(1557,0,0),
(1563,0,0),
(1569,0,0),
(11,837,838),
(12,836,839),
(1575,0,0),
(12,841,2),
(10,840,842),
(1587,0,0),
(1593,0,0),
(1599,0,0),
(11,845,846),
(12,844,847),
(1605,0,0),
(12,849,2),
(10,848,850),
(13,843,851),
(12,852,2),
(1611,0,0),
(1617,0,0),
(1623,0,0),
(11,855,856),
(12,854,857),
(1629,0,0),
(12,859,2),
(10,858,860),
(1635,0,0),
(1641,0,0),
(1647,0,0),
(11,863,864),
(12,862,865),
(1653,0,0),
(12,867,2),
(10,866,868),
(13,861,869),
(12,870,2),
(13,853,871),
(12,872,2),
(1659,0,0),
(1665,0,0),
(12,875,2),
(10,874,876),
(1671,0,0),
(1677,0,0),
(12,879,2),
(10,878,880),
(13,877,881),
(12,882,2),
(1683,0,0),
(1689,0,0),
(12,885,2),
(10,884,886),
(1695,0,0),
(13,887,888),
(12,889,2),
(13,883,890),
(12,891,2),
(13,873,892),
(12,893,2),
(1701,0,0),
(12,895,2),
(1707,0,0),
(12,897,2),
(13,896,898),
(12,899,2),
(1713,0,0),
(12,901,2),
(1719,0,0),
(13,902,903),
(12,904,2),
(13,900,905),
(12,906,2),
(13,894,907),
(12,908,2),
(12,909,2),
(1725,0,0),
(12,911,2),
(1731,0,0),
(12,913,2),
(13,912,914),
(12,915,2),
(1737,0,0),
(12,917,2),
(1743,0,0),
(12,919,2),
(13,918,920),
(12,921,2),
(13,916,922),
(12,923,2),
(1749,0,0),
(12,925,2),
(1755,0,0),
(13,926,927),
(12,928,2),
(1761,0,0),
(12,930,2),
(13,929,931),
(12,932,2),
(13,924,933),
(12,934,2),
(12,935,2),
(1767,0,0),
(12,937,2),
(1779,0,0),
(12,939,2),
(13,938,940),
(12,941,2),
(1785,0,0),
(12,943,2),
(1791,0,0),
(12,945,2),
(13,944,946),
(12,947,2),
(13,942,948),
(12,949,2),
(1797,0,0),
(12,951,2),
(1803,0,0),
(13,952,953),
(12,954,2),
(1809,0,0),
(12,956,2),
(13,955,957),
(12,958,2),
(13,950,959),
(12,960,2),
(12,961,2),
(1815,0,0),
(12,963,2),
(1821,0,0),
(12,965,2),
(13,964,966),
(12,967,2),
(1827,0,0),
(12,969,2),
(1833,0,0),
(12,971,2),
(13,970,972),
(12,973,2),
(13,968,974),
(12,975,2),
(1839,0,0),
(12,977,2),
(1845,0,0),
(12,979,2),
(13,978,980),
(12,981,2),
(13,976,982),
(12,983,2),
(12,984,2),
(1851,0,0),
(12,986,2),
(1863,0,0),
(12,988,2),
(10,987,989),
(1869,0,0),
(12,991,2),
(1875,0,0),
(12,993,2),
(10,992,994),
(13,990,995),
(12,996,2),
(1881,0,0),
(12,998,2),
(1887,0,0),
(12,1000,2),
(10,999,1001),
(1893,0,0),
(12,1003,2),
(1899,0,0),
(12,1005,2),
(10,1004,1006),
(13,1002,1007),
(12,1008,2),
(13,997,1009),
(12,1010,2),
(1905,0,0),
(12,1012,2),
(1911,0,0),
(12,1014,2),
(10,1013,1015),
(1917,0,0),
(12,1017,2),
(1923,0,0),
(12,1019,2),
(10,1018,1020),
(13,1016,1021),
(12,1022,2),
(1929,0,0),
(12,1024,2),
(1935,0,0),
(12,1026,2),
(10,1025,1027),
(1941,0,0),
(12,1029,2),
(1947,0,0),
(12,1031,2),
(10,1030,1032),
(13,1028,1033),
(12,1034,2),
(13,1023,1035),
(12,1036,2),
(13,1011,1037),
(12,1038,2),
(1953,0,0),
(12,1040,2),
(1959,0,0),
(12,1042,2),
(13,1041,1043),
(12,1044,2),
(1965,0,0),
(12,1046,2),
(1971,0,0),
(13,1047,1048),
(12,1049,2),
(13,1045,1050),
(12,1051,2),
(13,1039,1052),
(12,1053,2),
(12,1054,2),
(1983,0,0),
(12,1056,2),
(1995,0,0),
(12,1058,2),
(13,1057,1059),
(12,1060,2),
(2001,0,0),
(12,1062,2),
(2007,0,0),
(12,1064,2),
(13,1063,1065),
(12,1066,2),
(13,1061,1067),
(12,1068,2),
(2013,0,0),
(12,1070,2),
(2019,0,0),
(13,1071,1072),
(12,1073,2),
(2025,0,0),
(12,1075,2),
(13,1074,1076),
(12,1077,2),
(13,1069,1078),
(12,1079,2),
(12,1080,2),
(2031,0,0),
(12,1082,2),
(2043,0,0),
(12,1084,2),
(10,1083,1085),
(2049,0,0),
(12,1087,2),
(2055,0,0),
(12,1089,2),
(10,1088,1090),
(13,1086,1091),
(12,1092,2),
(2061,0,0),
(12,1094,2),
(2067,0,0),
(12,1096,2),
(10,1095,1097),
(2073,0,0),
(12,1099,2),
(2079,0,0),
(12,1101,2),
(10,1100,1102),
(13,1098,1103),
(12,1104,2),
(13,1093,1105),
(12,1106,2),
(2085,0,0),
(12,1108,2),
(2091,0,0),
(12,1110,2),
(10,1109,1111),
(2097,0,0),
(12,1113,2),
(2103,0,0),
(12,1115,2),
(10,1114,1116),
(13,1112,1117),
(12,1118,2),
(2109,0,0),
(12,1120,2),
(2115,0,0),
(12,1122,2),
(10,1121,1123),
(2121,0,0),
(12,1125,2),
(2127,0,0),
(12,1127,2),
(10,1126,1128),
(13,1124,1129),
(12,1130,2),
(13,1119,1131),
(12,1132,2),
(13,1107,1133),
(12,1134,2),
(2133,0,0),
(12,1136,2),
(2139,0,0),
(12,1138,2),
(13,1137,1139),
(12,1140,2),
(2145,0,0),
(12,1142,2),
(2151,0,0),
(13,1143,1144),
(12,1145,2),
(13,1141,1146),
(12,1147,2),
(13,1135,1148),
(12,1149,2),
(12,1150,2),
(2157,0,0),
(12,1152,2),
(2163,0,0),
(12,1154,2),
(10,1153,1155),
(2169,0,0),
(12,1157,2),
(2175,0,0),
(12,1159,2),
(10,1158,1160),
(13,1156,1161),
(12,1162,2),
(2181,0,0),
(12,1164,2),
(2187,0,0),
(12,1166,2),
(10,1165,1167),
(2193,0,0),
(12,1169,2),
(2199,0,0),
(12,1171,2),
(10,1170,1172),
(13,1168,1173),
(12,1174,2),
(13,1163,1175),
(12,1176,2),
(2205,0,0),
(12,1178,2),
(2211,0,0),
(12,1180,2),
(10,1179,1181),
(2217,0,0),
(12,1183,2),
(2223,0,0),
(12,1185,2),
(10,1184,1186),
(13,1182,1187),
(12,1188,2),
(2229,0,0),
(12,1190,2),
(2235,0,0),
(12,1192,2),
(10,1191,1193),
(2241,0,0),
(12,1195,2),
(2247,0,0),
(12,1197,2),
(10,1196,1198),
(13,1194,1199),
(12,1200,2),
(13,1189,1201),
(12,1202,2),
(13,1177,1203),
(12,1204,2),
(2253,0,0),
(12,1206,2),
(2259,0,0),
(12,1208,2),
(13,1207,1209),
(12,1210,2),
(2265,0,0),
(12,1212,2),
(2271,0,0),
(13,1213,1214),
(12,1215,2),
(13,1211,1216),
(12,1217,2),
(13,1205,1218),
(12,1219,2),
(12,1220,2),
(2277,0,0),
(12,1222,2),
(2283,0,0),
(12,1224,2),
(13,1223,1225),
(12,1226,2),
(2289,0,0),
(12,1228,2),
(2295,0,0),
(12,1230,2),
(13,1229,1231),
(12,1232,2),
(13,1227,1233),
(12,1234,2),
(2301,0,0),
(12,1236,2),
(2307,0,0),
(13,1237,1238),
(12,1239,2),
(2313,0,0),
(12,1241,2),
(13,1240,1242),
(12,1243,2),
(13,1235,1244),
(12,1245,2),
(12,1246,2),
(2319,0,0),
(12,1248,2),
(2331,0,0),
(2337,0,0),
(11,1250,1251),
(12,1252,2),
(10,1249,1253),
(2343,0,0),
(12,1255,2),
(2349,0,0),
(2355,0,0),
(11,1257,1258),
(12,1259,2),
(10,1256,1260),
(13,1254,1261),
(12,1262,2),
(2361,0,0),
(12,1264,2),
(2367,0,0),
(2373,0,0),
(11,1266,1267),
(12,1268,2),
(10,1265,1269),
(2379,0,0),
(12,1271,2),
(2385,0,0),
(2391,0,0),
(11,1273,1274),
(12,1275,2),
(10,1272,1276),
(13,1270,1277),
(12,1278,2),
(13,1263,1279),
(12,1280,2),
(2397,0,0),
(12,1282,2),
(2403,0,0),
(2409,0,0),
(11,1284,1285),
(12,1286,2),
(10,1283,1287),
(2415,0,0),
(12,1289,2),
(2421,0,0),
(2427,0,0),
(11,1291,1292),
(12,1293,2),
(10,1290,1294),
(13,1288,1295),
(12,1296,2),
(2433,0,0),
(12,1298,2),
(2439,0,0),
(12,1300,2),
(10,1299,1301),
(2445,0,0),
(12,1303,2),
(2451,0,0),
(12,1305,2),
(10,1304,1306),
(13,1302,1307),
(12,1308,2),
(13,1297,1309),
(12,1310,2),
(13,1281,1311),
(12,1312,2),
(2457,0,0),
(12,1314,2),
(2463,0,0),
(12,1316,2),
(10,1315,1317),
(2469,0,0),
(12,1319,2),
(2475,0,0),
(12,1321,2),
(10,1320,1322),
(13,1318,1323),
(12,1324,2),
(2481,0,0),
(2487,0,0),
(12,1327,2),
(10,1326,1328),
(2493,0,0),
(2499,0,0),
(12,1331,2),
(10,1330,1332),
(13,1329,1333),
(12,1334,2),
(13,1325,1335),
(12,1336,2),
(2505,0,0),
(2511,0,0),
(12,1339,2),
(10,1338,1340),
(2517,0,0),
(2523,0,0),
(12,1343,2),
(10,1342,1344),
(13,1341,1345),
(12,1346,2),
(2529,0,0),
(12,1348,2),
(13,1347,1349),
(12,1350,2),
(13,1337,1351),
(12,1352,2),
(13,1313,1353),
(12,1354,2),
(12,1355,2),
(2535,0,0),
(12,1357,2),
(2541,0,0),
(12,1359,2),
(10,1358,1360),
(2547,0,0),
(12,1362,2),
(2553,0,0),
(12,1364,2),
(10,1363,1365),
(13,1361,1366),
(12,1367,2),
(2559,0,0),
(12,1369,2),
(2565,0,0),
(12,1371,2),
(10,1370,1372),
(2571,0,0),
(12,1374,2),
(2577,0,0),
(12,1376,2),
(10,1375,1377),
(13,1373,1378),
(12,1379,2),
(13,1368,1380),
(12,1381,2),
(2583,0,0),
(12,1383,2),
(2589,0,0),
(12,1385,2),
(10,1384,1386),
(2595,0,0),
(12,1388,2),
(2601,0,0),
(12,1390,2),
(10,1389,1391),
(13,1387,1392),
(12,1393,2),
(2607,0,0),
(12,1395,2),
(2613,0,0),
(12,1397,2),
(10,1396,1398),
(2619,0,0),
(12,1400,2),
(2625,0,0),
(12,1402,2),
(10,1401,1403),
(13,1399,1404),
(12,1405,2),
(13,1394,1406),
(12,1407,2),
(13,1382,1408),
(12,1409,2),
(2631,0,0),
(12,1411,2),
(2637,0,0),
(12,1413,2),
(13,1412,1414),
(12,1415,2),
(2643,0,0),
(12,1417,2),
(2649,0,0),
(13,1418,1419),
(12,1420,2),
(13,1416,1421),
(12,1422,2),
(13,1410,1423),
(12,1424,2),
(12,1425,2),
(2655,0,0),
(12,1427,2),
(2661,0,0),
(12,1429,2),
(13,1428,1430),
(12,1431,2),
(2667,0,0),
(12,1433,2),
(2673,0,0),
(12,1435,2),
(13,1434,1436),
(12,1437,2),
(13,1432,1438),
(12,1439,2),
(2679,0,0),
(12,1441,2),
(2685,0,0),
(13,1442,1443),
(12,1444,2),
(2691,0,0),
(12,1446,2),
(13,1445,1447),
(12,1448,2),
(13,1440,1449),
(12,1450,2),
(12,1451,2),
(2703,0,0),
(12,1453,2),
(10,1454,2),
(2709,0,0),
(12,1456,2),
(10,1457,2),
(13,1455,1458),
(12,1459,2),
(2715,0,0),
(12,1461,2),
(10,1462,2),
(2721,0,0),
(12,1464,2),
(10,1465,2),
(13,1463,1466),
(12,1467,2),
(13,1460,1468),
(12,1469,2),
(2727,0,0),
(12,1471,2),
(10,1472,2),
(2733,0,0),
(12,1474,2),
(10,1475,2),
(13,1473,1476),
(12,1477,2),
(2739,0,0),
(12,1479,2),
(10,1480,2),
(2745,0,0),
(12,1482,2),
(10,1483,2),
(13,1481,1484),
(12,1485,2),
(13,1478,1486),
(12,1487,2),
(13,1470,1488),
(12,1489,2),
(2751,0,0),
(10,1491,2),
(2757,0,0),
(10,1493,2),
(13,1492,1494),
(12,1495,2),
(2763,0,0),
(10,1497,2),
(2769,0,0),
(10,1499,2),
(13,1498,1500),
(12,1501,2),
(13,1496,1502),
(12,1503,2),
(2775,0,0),
(12,1505,2),
(2781,0,0),
(12,1507,2),
(13,1506,1508),
(12,1509,2),
(13,1504,1510),
(12,1511,2),
(13,1490,1512),
(12,1513,2),
(12,1514,2),
(2787,0,0),
(12,1516,2),
(2793,0,0),
(12,1518,2),
(10,1517,1519),
(2799,0,0),
(12,1521,2),
(2805,0,0),
(12,1523,2),
(10,1522,1524),
(13,1520,1525),
(12,1526,2),
(2811,0,0),
(12,1528,2),
(2817,0,0),
(12,1530,2),
(10,1529,1531),
(2823,0,0),
(2829,0,0),
(12,1534,2),
(10,1533,1535),
(13,1532,1536),
(12,1537,2),
(13,1527,1538),
(12,1539,2),
(2835,0,0),
(2841,0,0),
(12,1542,2),
(10,1541,1543),
(2847,0,0),
(2853,0,0),
(12,1546,2),
(10,1545,1547),
(13,1544,1548),
(12,1549,2),
(2859,0,0),
(2865,0,0),
(12,1552,2),
(10,1551,1553),
(2871,0,0),
(13,1554,1555),
(12,1556,2),
(13,1550,1557),
(12,1558,2),
(13,1540,1559),
(12,1560,2),
(2877,0,0),
(12,1562,2),
(2883,0,0),
(12,1564,2),
(13,1563,1565),
(12,1566,2),
(2889,0,0),
(12,1568,2),
(2895,0,0),
(13,1569,1570),
(12,1571,2),
(13,1567,1572),
(12,1573,2),
(13,1561,1574),
(12,1575,2),
(12,1576,2),
(2907,0,0),
(12,1578,2),
(10,1579,2),
(2913,0,0),
(12,1581,2),
(10,1582,2),
(13,1580,1583),
(12,1584,2),
(2919,0,0),
(12,1586,2),
(10,1587,2),
(2925,0,0),
(12,1589,2),
(10,1590,2),
(13,1588,1591),
(12,1592,2),
(13,1585,1593),
(12,1594,2),
(2931,0,0),
(12,1596,2),
(10,1597,2),
(2937,0,0),
(12,1599,2),
(10,1600,2),
(13,1598,1601),
(12,1602,2),
(2943,0,0),
(12,1604,2),
(10,1605,2),
(2949,0,0),
(12,1607,2),
(10,1608,2),
(13,1606,1609),
(12,1610,2),
(13,1603,1611),
(12,1612,2),
(13,1595,1613),
(12,1614,2),
(2955,0,0),
(12,1616,2),
(10,1617,2),
(2961,0,0),
(12,1619,2),
(10,1620,2),
(13,1618,1621),
(12,1622,2),
(2967,0,0),
(12,1624,2),
(10,1625,2),
(2973,0,0),
(10,1627,2),
(13,1626,1628),
(12,1629,2),
(13,1623,1630),
(12,1631,2),
(2979,0,0),
(10,1633,2),
(2985,0,0),
(10,1635,2),
(13,1634,1636),
(12,1637,2),
(2991,0,0),
(10,1639,2),
(2997,0,0),
(10,1641,2),
(13,1640,1642),
(12,1643,2),
(13,1638,1644),
(12,1645,2),
(13,1632,1646),
(12,1647,2),
(13,1615,1648),
(12,1649,2),
(12,1650,2)]
def table : NodeTable := fun i=>nodes[i]?
def roots : Array ℕ := #[30,58,80,102,145,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,184,212,234,256,299,366,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,393,421,444,466,532,598,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,648,676,711,734,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,795,835,910,936,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,962,985,1055,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1081,1151,1221,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1247,1356,1426,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1452,2,1515,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1577,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,1651,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
theorem roots_size : roots.size = 841 := by decide
end CollatzConjecture.PrimeFreeForestData


/-! Component: PrimeFreeForestDefs (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs
open PadeBoxCoverage PrimeFreeLeafSemantics PrimeFreeLeafWitnesses
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

def sourceIndex (root : ℕ) : Fin 29 := ⟨(root/29)%29,by omega⟩
def targetIndex (root : ℕ) : Fin 29 := ⟨root%29,by omega⟩
def region (root : ℕ) : Box := rootBox 20000 (sourceIndex root) (targetIndex root) 1
def bound (root : ℕ) : ℚ :=
  (PrimeFreeGrowthMatrix.W (sourceIndex root) (targetIndex root):ℚ)/(2:ℚ)^40

def rootCheck (root : ℕ) : Bool :=
  semanticDAG PrimeFreeForestData.table refs 14 (PrimeFreeForestData.roots[root]!)
    (region root) (bound root)
def rootBlock (block : ℕ) : Bool :=
  (List.range 32).all (fun offset=>if 32*block+offset<841 then rootCheck (32*block+offset) else true)

def lowRegion (root : ℕ) : Box := Function.update (region root) 2 (0,7/10)
def lowRootCheck (root : ℕ) : Bool := retainedCheck (lowRegion root) (bound root)
def lowRootBlock (block : ℕ) : Bool :=
  (List.range 32).all (fun offset=>if 32*block+offset<841 then lowRootCheck (32*block+offset) else true)

theorem sourceIndex_eq (i j : Fin 29) : sourceIndex (29*i.val+j.val) = i := by
  apply Fin.ext
  simp only [sourceIndex]
  have := i.isLt
  have := j.isLt
  omega

theorem targetIndex_eq (i j : Fin 29) : targetIndex (29*i.val+j.val) = j := by
  apply Fin.ext
  simp only [targetIndex]
  have := i.isLt
  have := j.isLt
  omega

end CollatzConjecture.PrimeFreeForestDefs


/-! Component: PrimeFreeForestBlock0 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block0
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 0 = true := by decide +kernel
theorem low_checked : lowRootBlock 0 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block0


/-! Component: PrimeFreeForestBlock1 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block1
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 1 = true := by decide +kernel
theorem low_checked : lowRootBlock 1 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block1


/-! Component: PrimeFreeForestBlock2 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block2
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 2 = true := by decide +kernel
theorem low_checked : lowRootBlock 2 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block2


/-! Component: PrimeFreeForestBlock3 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block3
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 3 = true := by decide +kernel
theorem low_checked : lowRootBlock 3 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block3


/-! Component: PrimeFreeForestBlock4 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block4
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 4 = true := by decide +kernel
theorem low_checked : lowRootBlock 4 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block4


/-! Component: PrimeFreeForestBlock5 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block5
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 5 = true := by decide +kernel
theorem low_checked : lowRootBlock 5 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block5


/-! Component: PrimeFreeForestBlock6 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block6
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 6 = true := by decide +kernel
theorem low_checked : lowRootBlock 6 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block6


/-! Component: PrimeFreeForestBlock7 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block7
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 7 = true := by decide +kernel
theorem low_checked : lowRootBlock 7 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block7


/-! Component: PrimeFreeForestBlock8 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block8
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 8 = true := by decide +kernel
theorem low_checked : lowRootBlock 8 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block8


/-! Component: PrimeFreeForestBlock9 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block9
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 9 = true := by decide +kernel
theorem low_checked : lowRootBlock 9 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block9


/-! Component: PrimeFreeForestBlock10 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block10
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 10 = true := by decide +kernel
theorem low_checked : lowRootBlock 10 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block10


/-! Component: PrimeFreeForestBlock11 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block11
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 11 = true := by decide +kernel
theorem low_checked : lowRootBlock 11 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block11


/-! Component: PrimeFreeForestBlock12 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block12
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 12 = true := by decide +kernel
theorem low_checked : lowRootBlock 12 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block12


/-! Component: PrimeFreeForestBlock13 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block13
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 13 = true := by decide +kernel
theorem low_checked : lowRootBlock 13 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block13


/-! Component: PrimeFreeForestBlock14 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block14
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 14 = true := by decide +kernel
theorem low_checked : lowRootBlock 14 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block14


/-! Component: PrimeFreeForestBlock15 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block15
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 15 = true := by decide +kernel
theorem low_checked : lowRootBlock 15 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block15


/-! Component: PrimeFreeForestBlock16 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block16
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 16 = true := by decide +kernel
theorem low_checked : lowRootBlock 16 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block16


/-! Component: PrimeFreeForestBlock17 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block17
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 17 = true := by decide +kernel
theorem low_checked : lowRootBlock 17 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block17


/-! Component: PrimeFreeForestBlock18 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block18
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 18 = true := by decide +kernel
theorem low_checked : lowRootBlock 18 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block18


/-! Component: PrimeFreeForestBlock19 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block19
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 19 = true := by decide +kernel
theorem low_checked : lowRootBlock 19 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block19


/-! Component: PrimeFreeForestBlock20 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block20
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 20 = true := by decide +kernel
theorem low_checked : lowRootBlock 20 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block20


/-! Component: PrimeFreeForestBlock21 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block21
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 21 = true := by decide +kernel
theorem low_checked : lowRootBlock 21 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block21


/-! Component: PrimeFreeForestBlock22 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block22
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 22 = true := by decide +kernel
theorem low_checked : lowRootBlock 22 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block22


/-! Component: PrimeFreeForestBlock23 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block23
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 23 = true := by decide +kernel
theorem low_checked : lowRootBlock 23 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block23


/-! Component: PrimeFreeForestBlock24 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block24
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 24 = true := by decide +kernel
theorem low_checked : lowRootBlock 24 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block24


/-! Component: PrimeFreeForestBlock25 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block25
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 25 = true := by decide +kernel
theorem low_checked : lowRootBlock 25 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block25


/-! Component: PrimeFreeForestBlock26 (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestDefs.Block26
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
theorem checked : rootBlock 26 = true := by decide +kernel
theorem low_checked : lowRootBlock 26 = true := by decide +kernel
#print axioms checked
#print axioms low_checked
end CollatzConjecture.PrimeFreeForestDefs.Block26


/-! Component: PrimeFreeForestCertificate (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeForestCertificate
open PrimeFreeForestDefs PrimeFreeLeafSemantics PrimeFreeLeafWitnesses
open PadeBoxCoverage PrimeFreeLeafData
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem blocks_checked (b : Fin 27) : rootBlock b.val = true := by
  fin_cases b
  · exact Block0.checked
  · exact Block1.checked
  · exact Block2.checked
  · exact Block3.checked
  · exact Block4.checked
  · exact Block5.checked
  · exact Block6.checked
  · exact Block7.checked
  · exact Block8.checked
  · exact Block9.checked
  · exact Block10.checked
  · exact Block11.checked
  · exact Block12.checked
  · exact Block13.checked
  · exact Block14.checked
  · exact Block15.checked
  · exact Block16.checked
  · exact Block17.checked
  · exact Block18.checked
  · exact Block19.checked
  · exact Block20.checked
  · exact Block21.checked
  · exact Block22.checked
  · exact Block23.checked
  · exact Block24.checked
  · exact Block25.checked
  · exact Block26.checked

theorem low_blocks_checked (b : Fin 27) : lowRootBlock b.val = true := by
  fin_cases b
  · exact Block0.low_checked
  · exact Block1.low_checked
  · exact Block2.low_checked
  · exact Block3.low_checked
  · exact Block4.low_checked
  · exact Block5.low_checked
  · exact Block6.low_checked
  · exact Block7.low_checked
  · exact Block8.low_checked
  · exact Block9.low_checked
  · exact Block10.low_checked
  · exact Block11.low_checked
  · exact Block12.low_checked
  · exact Block13.low_checked
  · exact Block14.low_checked
  · exact Block15.low_checked
  · exact Block16.low_checked
  · exact Block17.low_checked
  · exact Block18.low_checked
  · exact Block19.low_checked
  · exact Block20.low_checked
  · exact Block21.low_checked
  · exact Block22.low_checked
  · exact Block23.low_checked
  · exact Block24.low_checked
  · exact Block25.low_checked
  · exact Block26.low_checked

theorem root_checked (n : ℕ) (hn : n < 841) : rootCheck n = true := by
  have hb : n / 32 < 27 := by omega
  have h : (List.range 32).all (fun k =>
      if 32*(n/32)+k<841 then rootCheck (32*(n/32)+k) else true) = true :=
    blocks_checked ⟨n/32,hb⟩
  have hk : n % 32 < 32 := Nat.mod_lt _ (by omega)
  have hc := List.all_eq_true.mp h (n%32) (List.mem_range.mpr hk)
  have he : 32*(n/32)+n%32=n := by omega
  rw [he] at hc
  simpa only [ite_eq_left hn] using hc

theorem low_root_checked (n : ℕ) (hn : n < 841) : lowRootCheck n = true := by
  have hb : n / 32 < 27 := by omega
  have h : (List.range 32).all (fun k =>
      if 32*(n/32)+k<841 then lowRootCheck (32*(n/32)+k) else true) = true :=
    low_blocks_checked ⟨n/32,hb⟩
  have hk : n % 32 < 32 := Nat.mod_lt _ (by omega)
  have hc := List.all_eq_true.mp h (n%32) (List.mem_range.mpr hk)
  have he : 32*(n/32)+n%32=n := by omega
  rw [he] at hc
  simpa only [ite_eq_left hn] using hc

theorem high_bound (n : ℕ) (hn : n < 841) {x : Point}
    (hx : Mem (region n) x)
    (hforbid : ∀ r ∈ refs, ¬PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) r.place 250
      ((rowAt r.place r.index).d/(2:ℚ)^40)
      ((rowAt r.place r.index).p/(2:ℚ)^40)
      ((rowAt r.place r.index).q/(2:ℚ)^40) x) :
    PadeForwardCorners.forward (Real.log 3/Real.log 2) x 2 ≤ (bound n:ℝ) :=
  semanticDAG_sound all_checked (root_checked n hn) hx hforbid

theorem low_bound (n : ℕ) (hn : n < 841) {x : Point}
    (hx : Mem (lowRegion n) x) :
    PadeForwardCorners.forward (Real.log 3/Real.log 2) x 2 ≤ (bound n:ℝ) :=
  PadeCornerEvaluation.retained_sound hx (low_root_checked n hn)

#print axioms high_bound
#print axioms low_bound
end CollatzConjecture.PrimeFreeForestCertificate


/-! Component: PrimeFreePointBound (component credits retained above). -/

/-!
The completed prime-free finite certificate, interpreted on the full closed
lambda-domain. The chosen bin depends on one cofactor coordinate only; the
same endpoint therefore has the same state on both incident cycle edges.
-/
namespace CollatzConjecture.PrimeFreePointBound
open PadeBoxCoverage PrimeFreeForestDefs PrimeFreeLeafData PrimeFreeLeafWitnesses
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
noncomputable section

def binOf (x : ℝ) : Fin 29 :=
  if h : 0≤x ∧ x≤1 then Classical.choose (bins_cover x h.1 h.2) else 0

theorem binOf_spec {x : ℝ} (hx0 : 0≤x) (hx1 : x≤1) :
    (PadeBoxCoverage.partition (binOf x).castSucc:ℝ)≤x ∧
      x≤PadeBoxCoverage.partition (binOf x).succ := by
  have hx : 0≤x ∧ x≤1 := ⟨hx0,hx1⟩
  simp only [binOf,dite_eq_left hx]
  exact Classical.choose_spec (bins_cover x hx0 hx1)

def Domain (x : Point) : Prop :=
  ∀ k : Fin 6, 0≤x k ∧ x k≤(![1,1,1,1,1/20000,1/(2:ℝ)^40] : Fin 6→ℝ) k

def NoWitness (x : Point) : Prop :=
  ∀ r ∈ refs, ¬PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2) r.place 250
    ((rowAt r.place r.index).d/(2:ℚ)^40)
    ((rowAt r.place r.index).p/(2:ℚ)^40)
    ((rowAt r.place r.index).q/(2:ℚ)^40) x

theorem point_bound {x : Point} (hdom : Domain x) (hforbid : NoWitness x) :
    PadeForwardCorners.forward (Real.log 3/Real.log 2) x 2 ≤
      (PrimeFreeGrowthMatrix.W (binOf (x 0)) (binOf (x 1)):ℝ)/(2:ℝ)^40 := by
  let i := binOf (x 0)
  let j := binOf (x 1)
  let n := 29*i.val+j.val
  have hn : n<841 := by dsimp only [n];have := i.isLt;have := j.isLt;omega
  have h0 := binOf_spec (hdom 0).1 (hdom 0).2
  have h1 := binOf_spec (hdom 1).1 (hdom 1).2
  have hroot : region n = PadeBoxCoverage.rootBox 20000 i j 1 := by
    simp only [region,n,sourceIndex_eq,targetIndex_eq]
  have hb : (bound n:ℝ) = (PrimeFreeGrowthMatrix.W i j:ℝ)/(2:ℝ)^40 := by
    simp only [bound,n,sourceIndex_eq,targetIndex_eq,Rat.cast_div,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_ofNat]
  suffices h : PadeForwardCorners.forward (Real.log 3/Real.log 2) x 2 ≤ (bound n:ℝ) by
    simpa only [hb] using h
  by_cases hrho : x 2≤(7/10:ℝ)
  · apply PrimeFreeForestCertificate.low_bound n hn
    intro k
    fin_cases k
    · simpa [lowRegion,hroot,PadeBoxCoverage.rootBox] using h0
    · simpa [lowRegion,hroot,PadeBoxCoverage.rootBox] using h1
    · simpa [lowRegion] using And.intro (hdom 2).1 hrho
    · simpa [lowRegion,hroot,PadeBoxCoverage.rootBox] using hdom 3
    · simpa [lowRegion,hroot,PadeBoxCoverage.rootBox] using hdom 4
    · simpa [lowRegion,hroot,PadeBoxCoverage.rootBox] using hdom 5
  · apply PrimeFreeForestCertificate.high_bound n hn ?_ hforbid
    rw [hroot]
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · simpa [PadeBoxCoverage.rootBox] using And.intro (lt_of_not_ge hrho).le (hdom 2).2
    · simpa [PadeBoxCoverage.rootBox] using hdom 3
    · simpa [PadeBoxCoverage.rootBox] using hdom 4
    · simpa [PadeBoxCoverage.rootBox] using hdom 5

#print axioms point_bound
end
end CollatzConjecture.PrimeFreePointBound


/-! Component: PrimeFreeMemoRows (component credits retained above). -/
namespace CollatzConjecture.PrimeFreeMemoRows
open PrimeFreeLeafData PrimeFreeLeafWitnesses PadeContactRows PadePrimeFreeWitness
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

def rowIndex (place : Bool) (k : ℕ) : Fin 7 :=
  ⟨if place then (k+1)%7 else 0, by split <;> omega⟩

def Matches (place : Bool) (k : ℕ) : Prop :=
  let i := rowIndex place k
  (primeFree i).three=place ∧
    (rowAt place k).d/(2:ℚ)^40=(primeFree i).d ∧
    (rowAt place k).p/(2:ℚ)^40=(numeratorRate i).rate ∧
    (rowAt place k).q/(2:ℚ)^40=(denominatorRate i).rate

instance (place : Bool) (k : ℕ) : Decidable (Matches place k) := by
  unfold Matches
  infer_instance

theorem all_matches : ∀ place : Bool, ∀ k : Fin (if place then 6 else 1),
    Matches place k.val := by decide +kernel

/-- The proof-backed memo table uses exactly the seven already-proved
arithmetic rows, including their exact rational D, P and Q constants. -/
theorem noWitness_of_rows {x : PadeBoxCoverage.Point}
    (hrows : ∀ i : Fin 7, ¬PadeForwardCorners.ValidWitness (Real.log 3/Real.log 2)
      (primeFree i).three 250 (primeFree i).d (numeratorRate i).rate (denominatorRate i).rate x) :
    PrimeFreePointBound.NoWitness x := by
  intro r hr hv
  have hvalid := List.all_eq_true.mp all_valid r hr
  have hindex : r.index < if r.place then 6 else 1 := (of_decide_eq_true hvalid).2
  obtain ⟨hp,hd,hP,hQ⟩ := all_matches r.place ⟨r.index,hindex⟩
  apply hrows (rowIndex r.place r.index)
  simpa only [hp,←hd,←hP,←hQ,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat] using hv

#print axioms all_matches
#print axioms noWitness_of_rows
end CollatzConjecture.PrimeFreeMemoRows


/-! Component: PrimeFreeActualEdge (component credits retained above). -/

/-!
Transport of the checked finite matrix entry to an actual integer cycle edge.
The final consumer below will supply the arithmetic no-witness proof rather
than assume it. Structural cycle/master normalization and all interval facts
are the existing authors' results, imported unchanged.
-/
namespace CollatzConjecture.PrimeFreeActual
open HeavyCyclic ActualTrueTrough HercherFloor
open PrimeFreePointBound CompleteRunNormalization
set_option maxHeartbeats 2000000
noncomputable section
variable (w : List ℕ) [NeZero (heavy w).card]

def cofactorCoordinate (s : Fin (heavy w).card) (k : ℕ) : ℝ :=
  Real.logb 2 (cofactor w (phase w s k):ℝ)/height w s k

def state (s : Fin (heavy w).card) (k : ℕ) : Fin 29 := binOf (cofactorCoordinate w s k)

variable (ha : ∀ b ∈ w,0<b) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
include ha hd hi

theorem actual_point_domain (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (hb : 20000≤height w s b) (hj : 20000≤height w s j) :
    Domain (actualParameters w s b j) :=
  actual_parameters_domain w ha hd hi s hedge 20000 (by norm_num) hb hj

theorem actual_forward_ratio (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) :
    PadeForwardCorners.forward (Real.log 3/Real.log 2) (actualParameters w s b j) 2 =
      height w s j/height w s b := by
  have h := actual_forward_equations w ha hd hi s hedge
  exact h.2.2.1

/-- Exact actual edge interface. The complete theorem discharges `hforbid`
from the actual positive integer master and the fourteen rate bounds. -/
theorem edge_growth_of_noWitness (s : Fin (heavy w).card) {b j : ℕ}
    (hedge : edge w s b j) (hb : 20000≤height w s b) (hj : 20000≤height w s j)
    (hforbid : NoWitness (actualParameters w s b j)) :
    height w s j≤(PrimeFreeGrowthMatrix.W (state w s b) (state w s j):ℝ)/(2:ℝ)^40*
      height w s b := by
  have hf := point_bound (actual_point_domain w ha hd hi s hedge hb hj) hforbid
  rw [actual_forward_ratio w ha hd hi s hedge] at hf
  have hH : 0<height w s b := by linarith
  apply (div_le_iff₀ hH).mp
  exact hf

#print axioms edge_growth_of_noWitness
end
end CollatzConjecture.PrimeFreeActual


/-! Component: PrimeFreeActualPath (component credits retained above). -/

/-!
Final path/Growth/count consumer delegated by the existing m-d257 owner.
The sole remaining interface is an actual per-edge estimate with ONE
consistent state sequence for each actual trough enumeration. The main
integration source supplies that interface from the checked certificate
and actual no-witness theorem. This file does not assert it as an axiom.

The original matrix, actual-cycle normalization and94-budget authors
retain their full mathematics/proof credits. No standalone helper job.
-/
namespace CollatzConjecture.PrimeFreeActualPath
open HeavyCyclic HercherFloor HercherThreeRise ActualTrueTrough

/-- One state sequence is shared by all consecutive edges. In particular,
the target state of one edge is the source state of the next edge. -/
def HighEdges (w : List ℕ) [NeZero (heavy w).card] : Prop :=
  ∀ (s : Fin (heavy w).card) (a : ℕ → ℕ),
    ActualLastLowTrough.TroughIndices w s a →
    ∃ state : ℕ → Fin 29, ∀ k : ℕ,
      (20000 : ℝ) ≤ height w s (a k) →
      (20000 : ℝ) ≤ height w s (a (k+1)) →
      height w s (a (k+1)) ≤
        ((PrimeFreeGrowthMatrix.W (state k) (state (k+1)) : ℝ)/(2 : ℝ)^40)*
          height w s (a k)

private theorem height_nonneg (w : List ℕ) [NeZero (heavy w).card]
    (hd : 0 < cycleDenominator w) (s : Fin (heavy w).card) (j : ℕ) :
    0 ≤ height w s j :=
  (actualClock_pos w hd (phase w s j)).le

/-- Uniform high-path bound, without a heavy-count cap, finite convergence,
nu-chart assumption, or additional quantitative growth premise. -/
theorem path_bound (w : List ℕ) [NeZero (heavy w).card]
    (hd : 0 < cycleDenominator w) (edges : HighEdges w)
    (s : Fin (heavy w).card) (a : ℕ → ℕ)
    (ht : ActualLastLowTrough.TroughIndices w s a)
    (b r : ℕ) (hbr : b ≤ r)
    (hh : ∀ k, b ≤ k → k ≤ r → (20000 : ℝ) ≤ height w s (a k)) :
    height w s (a r) ≤
      (21/20 : ℝ)*(77739/50000 : ℝ)^(r-b)*height w s (a b) := by
  obtain ⟨state,he⟩ := edges s a ht
  apply PrimeFreeGrowthMatrix.height_bound_between
    (fun k => height w s (a k)) state
    (fun k => height_nonneg w hd s (a k)) b r hbr
  intro k hbk hkr
  exact he k (hh k hbk (by omega)) (hh (k+1) (by omega) (by omega))

/-- The exact accepted WeakGrowthBudget interface. Its50-billion height
threshold is stronger than the20000 endpoint floor needed by the edges. -/
theorem growth_of_edges (w : List ℕ) [NeZero (heavy w).card]
    (hd : 0 < cycleDenominator w) (edges : HighEdges w) :
    WeakGrowthBudget.Growth w WeakGrowthBudget.primeFreeRate (6/5) := by
  intro s a ht b r hbr hh
  have hfloor : (20000 : ℝ) ≤ Uniform169.H := by norm_num [Uniform169.H]
  have hp := path_bound w hd edges s a ht b r hbr
    (fun k hbk hkr => hfloor.trans (hh k hbk hkr))
  have hpow : (0 : ℝ) ≤ (77739/50000 : ℝ)^(r-b) := by positivity
  have hs : (0 : ℝ) ≤ height w s (a b) := height_nonneg w hd s (a b)
  have hc : (21/20 : ℝ) ≤ 6/5 := by norm_num
  change height w s (a r) ≤
    (6/5 : ℝ)*(77739/50000 : ℝ)^(r-b)*height w s (a b)
  exact hp.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hpow) hs)

/-- Once the final source proves HighEdges, only the existing verified
convergence input remains non-structural in the94-count theorem. -/
theorem at_least_94_of_edges
    (verified : ∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (edges : HighEdges w) :
    94 ≤ w.countP (fun a => decide (2 ≤ a)) :=
  WeakGrowthBudget.at_least_94_of_weak_growth verified w ha hd hi hne
    (growth_of_edges w hd edges)

#print axioms path_bound
#print axioms growth_of_edges
#print axioms at_least_94_of_edges
end CollatzConjecture.PrimeFreeActualPath


/-! Component: PrimeFreeGrowthActualMain (component credits retained above). -/

/-!
# Complete prime-free growth on actual Collatz cycle troughs

All arithmetic, normalized-domain, leaf, complete-cover and matrix hypotheses
are discharged. Only positivity/integrality of an actual positive cycle word
remain in Growth. The verified2^71 hypothesis enters ONLY the94-count corollary.
The existing source277, physical normalization, cofactor/master, finite matrix,
corner propagation, log/rate and path/count authors retain their full credits.
-/
namespace CollatzConjecture.PrimeFreeGrowthActual
open HeavyCyclic ActualTrueTrough HercherFloor

theorem high_edges (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ b ∈ w,0<b) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    PrimeFreeActualPath.HighEdges w := by
  intro s a ht
  refine ⟨fun k=>PrimeFreeActual.state w s (a k),?_⟩
  intro k hb hj
  have he := CompleteRunNormalization.edge_of_troughIndices w s ht k
  apply PrimeFreeActual.edge_growth_of_noWitness w ha hd hi s he hb hj
  exact PrimeFreeMemoRows.noWitness_of_rows
    (fun i=>by simpa only [PadeContactRows.all_prime_free_nstar,Nat.cast_ofNat,PadeContactRows.theta] using
      PadeActualWitness.actual_edge_no_witness w ha hd hi s he i)

/-- The complete high-path theorem: no Growth, row, cover, prime, count-cap,
or finite-convergence assumption. The factor21/20 is paid once per interval. -/
theorem growth20000 (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ b ∈ w,0<b) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1)
    (s : Fin (heavy w).card) (a : ℕ → ℕ)
    (ht : ActualLastLowTrough.TroughIndices w s a) (b r : ℕ) (hbr : b≤r)
    (hh : ∀ k,b≤k→k≤r→(20000:ℝ)≤height w s (a k)) :
    height w s (a r)≤(21/20:ℝ)*(77739/50000:ℝ)^(r-b)*height w s (a b) :=
  PrimeFreeActualPath.path_bound w hd (high_edges w ha hd hi) s a ht b r hbr hh

/-- The accepted weak-growth API, now PROVED on actual cycles. -/
theorem growth (w : List ℕ) [NeZero (heavy w).card]
    (ha : ∀ b ∈ w,0<b) (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) :
    WeakGrowthBudget.Growth w WeakGrowthBudget.primeFreeRate (6/5) :=
  PrimeFreeActualPath.growth_of_edges w hd (high_edges w ha hd hi)

#print axioms high_edges
#print axioms growth20000
#print axioms growth
end CollatzConjecture.PrimeFreeGrowthActual

namespace CollatzConjecture.WeakGrowthBudget
open HeavyCyclic

/-- Existing count consequence with Growth discharged. The convergence
range through2^71 is the only nonstructural hypothesis. -/
theorem at_least_94
    (verified : ∀ n : ℕ,0<n→n<2^71→ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w,0<a)
    (hd : 0<cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1) :
    94≤w.countP (fun a=>decide (2≤a)) :=
  PrimeFreeActualPath.at_least_94_of_edges verified w ha hd hi hne
    (PrimeFreeGrowthActual.high_edges w ha hd hi)

#print axioms at_least_94
end CollatzConjecture.WeakGrowthBudget
