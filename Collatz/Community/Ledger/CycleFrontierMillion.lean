import Collatz.Community.Ledger.CyclePackingFrontier
import Collatz.Community.Ledger.FiniteDescentMillionBlock1
import Collatz.Community.Ledger.FiniteDescentMillionBlock2

/-!
# The complete unconditional million-state cycle frontier

This single landing combines the remaining two finite-descent certificates,
finite convergence, exact packing-gap arithmetic and the original-target
counterexample equivalence. The public namespaces and proof statements are
unchanged from the independently checked modular sources. Combining unpublished
modules reduces shared queue admissions without a new mathematical assumption.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.FiniteDescentMillionBlock3

open FiniteDescentCertificates

attribute [local irreducible] FiniteDescentCertificates.oddCheck

theorem block_10 : oddCheck 287 250000 25000 = true := by decide +kernel

theorem block_11 : oddCheck 287 275000 25000 = true := by decide +kernel

theorem block_12 : oddCheck 287 300000 25000 = true := by decide +kernel

theorem block_13 : oddCheck 287 325000 25000 = true := by decide +kernel

theorem block_14 : oddCheck 287 350000 25000 = true := by decide +kernel

theorem check : oddCheck 287 250000 125000 = true := by
  have h3 : oddCheck 287 325000 50000 = true :=
    oddCheck_concat (H := 287) (lo := 325000) (a := 25000) (b := 25000) block_13 block_14
  have h2 : oddCheck 287 300000 75000 = true :=
    oddCheck_concat (H := 287) (lo := 300000) (a := 25000) (b := 50000) block_12 h3
  have h1 : oddCheck 287 275000 100000 = true :=
    oddCheck_concat (H := 287) (lo := 275000) (a := 25000) (b := 75000) block_11 h2
  have h0 : oddCheck 287 250000 125000 = true :=
    oddCheck_concat (H := 287) (lo := 250000) (a := 25000) (b := 100000) block_10 h1
  exact h0

#print axioms check

end CollatzConjecture.FiniteDescentMillionBlock3

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.FiniteDescentMillionBlock4

open FiniteDescentCertificates

attribute [local irreducible] FiniteDescentCertificates.oddCheck

theorem block_15 : oddCheck 287 375000 25000 = true := by decide +kernel

theorem block_16 : oddCheck 287 400000 25000 = true := by decide +kernel

theorem block_17 : oddCheck 287 425000 25000 = true := by decide +kernel

theorem block_18 : oddCheck 287 450000 25000 = true := by decide +kernel

theorem block_19 : oddCheck 287 475000 24999 = true := by decide +kernel

theorem check : oddCheck 287 375000 124999 = true := by
  have h3 : oddCheck 287 450000 49999 = true :=
    oddCheck_concat (H := 287) (lo := 450000) (a := 25000) (b := 24999) block_18 block_19
  have h2 : oddCheck 287 425000 74999 = true :=
    oddCheck_concat (H := 287) (lo := 425000) (a := 25000) (b := 49999) block_17 h3
  have h1 : oddCheck 287 400000 99999 = true :=
    oddCheck_concat (H := 287) (lo := 400000) (a := 25000) (b := 74999) block_16 h2
  have h0 : oddCheck 287 375000 124999 = true :=
    oddCheck_concat (H := 287) (lo := 375000) (a := 25000) (b := 99999) block_15 h1
  exact h0

#print axioms check

end CollatzConjecture.FiniteDescentMillionBlock4

/-! # Unconditional convergence through one million

Twenty disjoint kernel-checked odd-start descent blocks cover 3 through 999999.
Strong induction supplies convergence of the whole interval, including the
last even endpoint. All computations use the official ordinary Collatz map.
-/

namespace CollatzConjecture.FiniteConvergenceMillion

open FiniteDescentCertificates
attribute [local irreducible] FiniteDescentCertificates.oddCheck

theorem odd_check : oddCheck 287 0 499999 = true := by
  have h2 : oddCheck 287 250000 249999 = true :=
    oddCheck_concat (H := 287) (lo := 250000) (a := 125000) (b := 124999)
      FiniteDescentMillionBlock3.check FiniteDescentMillionBlock4.check
  have h1 : oddCheck 287 125000 374999 = true :=
    oddCheck_concat (H := 287) (lo := 125000) (a := 125000) (b := 249999)
      FiniteDescentMillionBlock2.check h2
  exact oddCheck_concat (H := 287) (lo := 0) (a := 125000) (b := 374999)
    FiniteDescentMillionBlock1.check h1

theorem reachesOne_le_999999 (n : ℕ) (hn : 0 < n) (hB : n ≤ 999999) :
    ReachesOne n := converges_of_oddCheck odd_check n hn hB

theorem reachesOne_le_million (n : ℕ) (hn : 0 < n) (hB : n ≤ 1000000) :
    ReachesOne n := by
  by_cases hsmall : n ≤ 999999
  · exact reachesOne_le_999999 n hn hsmall
  · have he : n = 1000000 := by omega
    subst n
    apply (reachesOne_iff_iterate 1 1000000).mp
    change ReachesOne 500000
    exact reachesOne_le_999999 500000 (by decide) (by decide)

theorem cycleRoot_eq_one_of_cycleValue_le_million {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hB : cycleValue w ≤ 1000000) : cycleRoot w = 1 :=
  PeriodicStateConvergence.cycleRoot_eq_one_of_finite_convergence
    reachesOne_le_million ha hd hi hB

theorem nontrivial_cycleValue_gt_million {w : List ℕ}
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) : 1000000 < cycleValue w :=
  PeriodicStateConvergence.nontrivial_cycleValue_gt_of_finite_convergence
    reachesOne_le_million ha hd hi hne

#print axioms odd_check
#print axioms reachesOne_le_million
#print axioms cycleRoot_eq_one_of_cycleValue_le_million
#print axioms nontrivial_cycleValue_gt_million

end CollatzConjecture.FiniteConvergenceMillion

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
set_option exponentiation.threshold 30000

/-! # Exact arithmetic for the million-state cycle frontier

All numerical certificates are reduced in Lean's kernel. Repeated squaring is
proved equal to ordinary powers in CyclePackingFrontier.
-/

namespace CollatzConjecture.MillionCycleArithmetic

open CyclePackingFrontier

def certifiedGaps (B lo : ℕ) : List ℕ → Bool
  | [] => true
  | s :: ss =>
      (decide (npowBinRec (s - 1) (2 : ℕ) ≤ npowBinRec (lo + 1) (3 : ℕ)) &&
        decide ((B + 2 * (lo + 1)) * npowBinRec (6 * (lo + 1)) (3 : ℕ) ≤
          B * npowBinRec (6 * s) (2 : ℕ))) && certifiedGaps B (lo + 1) ss

theorem gap_of_lower_exponent {B k s : ℕ}
    (hl : (2 : ℕ) ^ (s - 1) ≤ 3 ^ k)
    (hg : (B + 2 * k) * 3 ^ (6 * k) ≤ B * 2 ^ (6 * s)) :
    (B + 2 * k) * 3 ^ (6 * k) ≤ B * 2 ^ (6 * CycleHeightGap.firstSum k) := by
  have hlog : Nat.log2 (3 ^ k) < CycleHeightGap.firstSum k := by
    simp [CycleHeightGap.firstSum]
  rw [Nat.log2_eq_log_two] at hlog
  have hp : (3 : ℕ) ^ k < 2 ^ CycleHeightGap.firstSum k :=
    (Nat.log_lt_iff_lt_pow (by decide) (by positivity)).mp hlog
  have hs : s ≤ CycleHeightGap.firstSum k := by
    by_contra! hbad
    have ht : CycleHeightGap.firstSum k ≤ s - 1 := by omega
    have hpow := Nat.pow_le_pow_right (n := 2) (by decide) ht
    exact (not_lt_of_ge (hpow.trans hl)) hp
  exact hg.trans (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.mul_le_mul_left 6 hs)))

theorem certifiedGaps_spec (B : ℕ) (ss : List ℕ) (lo : ℕ)
    (hc : certifiedGaps B lo ss = true) : ∀ j < ss.length,
      (B + 2 * (lo + j + 1)) * 3 ^ (6 * (lo + j + 1)) ≤
        B * 2 ^ (6 * CycleHeightGap.firstSum (lo + j + 1)) := by
  induction ss generalizing lo with
  | nil => simp
  | cons s ss ih =>
    simp only [certifiedGaps, Bool.and_eq_true, decide_eq_true_eq,
      npowBinRec_eq_pow] at hc
    obtain ⟨⟨hl, hg⟩, ht⟩ := hc
    intro j hj
    cases j with
    | zero => simpa using gap_of_lower_exponent hl hg
    | succ j =>
      have hj' : j < ss.length := by simpa using hj
      simpa only [Nat.add_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (lo + 1) ht j hj'

private def gapSums : List ℕ := [
  2, 4, 5, 7, 8, 10, 12, 13, 15, 16, 18, 20, 21, 23, 24, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40,
  42, 43, 45, 46, 48, 50, 51, 53, 54, 56, 58, 59, 61, 62, 64, 65, 67, 69, 70, 72, 73, 75, 77, 78, 80,
  81, 83, 85, 86, 88, 89, 91, 92, 94, 96, 97, 99, 100, 102, 104, 105, 107, 108, 110, 111, 113, 115, 116, 118, 119,
  121, 123, 124, 126, 127, 129, 130, 132, 134, 135, 137, 138, 140, 142, 143, 145, 146, 148, 149, 151, 153, 154, 156, 157, 159,
  161, 162, 164, 165, 167, 169, 170, 172, 173, 175, 176, 178, 180, 181, 183, 184, 186, 188, 189, 191, 192, 194, 195, 197, 199,
  200, 202, 203, 205, 207, 208, 210, 211, 213, 214, 216, 218, 219, 221, 222, 224, 226, 227, 229, 230, 232, 233, 235, 237, 238,
  240, 241, 243, 245, 246, 248, 249, 251, 253, 254, 256, 257, 259, 260, 262, 264, 265, 267, 268, 270, 272, 273, 275, 276, 278,
  279, 281, 283, 284, 286, 287, 289, 291, 292, 294, 295, 297, 298, 300, 302, 303, 305, 306, 308, 310, 311, 313, 314, 316, 317,
  319, 321, 322, 324, 325, 327, 329, 330, 332, 333, 335, 337, 338, 340, 341, 343, 344, 346, 348, 349, 351, 352, 354, 356, 357,
  359, 360, 362, 363, 365, 367, 368, 370, 371, 373, 375, 376, 378, 379, 381, 382, 384, 386, 387, 389, 390, 392, 394, 395, 397,
  398, 400, 401, 403, 405, 406, 408, 409, 411, 413, 414, 416, 417, 419, 421, 422, 424, 425, 427, 428, 430, 432, 433, 435, 436,
  438, 440, 441, 443, 444, 446, 447, 449, 451, 452, 454, 455, 457, 459, 460, 462, 463, 465, 466, 468, 470, 471, 473, 474, 476,
  478, 479, 481, 482, 484, 485, 487, 489, 490, 492, 493, 495, 497, 498, 500, 501, 503, 505, 506, 508, 509, 511, 512, 514, 516,
  517, 519, 520, 522, 524, 525, 527, 528, 530, 531, 533, 535, 536, 538, 539, 541, 543, 544, 546, 547, 549, 550, 552, 554, 555,
  557, 558, 560, 562, 563, 565, 566, 568, 570, 571, 573, 574, 576, 577, 579, 581, 582, 584, 585, 587, 589, 590, 592, 593, 595,
  596, 598, 600, 601, 603, 604, 606, 608, 609, 611, 612, 614, 615, 617, 619, 620, 622, 623, 625, 627, 628, 630, 631, 633, 634,
  636, 638, 639, 641, 642, 644, 646, 647, 649, 650, 652, 654, 655, 657, 658, 660, 661, 663, 665, 666, 668, 669, 671, 673, 674,
  676, 677, 679, 680, 682, 684, 685, 687, 688, 690, 692, 693, 695, 696, 698, 699, 701, 703, 704, 706, 707, 709, 711, 712, 714,
  715, 717, 718, 720, 722, 723, 725, 726, 728, 730, 731, 733, 734, 736, 738, 739, 741, 742, 744, 745, 747, 749, 750, 752, 753,
  755, 757, 758, 760, 761, 763, 764, 766, 768, 769, 771, 772, 774, 776, 777, 779, 780, 782, 783, 785, 787, 788, 790, 791, 793,
  795, 796, 798, 799, 801, 802, 804, 806, 807, 809, 810, 812, 814, 815, 817, 818, 820, 822, 823, 825, 826, 828, 829, 831, 833,
  834, 836, 837, 839, 841, 842, 844, 845, 847, 848, 850, 852, 853, 855, 856, 858, 860, 861, 863, 864, 866, 867, 869, 871, 872,
  874, 875, 877, 879, 880, 882, 883, 885, 886, 888, 890, 891, 893, 894, 896, 898, 899, 901, 902, 904, 906, 907, 909, 910, 912,
  913, 915, 917, 918, 920, 921, 923, 925, 926, 928, 929, 931, 932, 934, 936, 937, 939, 940, 942, 944, 945, 947, 948, 950, 951,
  953, 955, 956, 958, 959, 961, 963, 964, 966, 967, 969, 970, 972, 974, 975, 977, 978, 980, 982, 983, 985, 986, 988, 990, 991,
  993, 994, 996, 997, 999, 1001, 1002, 1004, 1005, 1007, 1009, 1010, 1012, 1013, 1015, 1016, 1018, 1020, 1021, 1023, 1024, 1026, 1028, 1029, 1031,
  1032, 1034, 1035, 1037, 1039, 1040, 1042, 1043, 1045, 1047, 1048, 1050, 1051, 1053, 1055, 1056, 1058, 1059, 1061, 1062, 1064, 1066, 1067, 1069, 1070,
  1072, 1074, 1075, 1077, 1078, 1080, 1081, 1083, 1085, 1086, 1088, 1089, 1091, 1093, 1094, 1096, 1097, 1099, 1100, 1102, 1104, 1105, 1107, 1108, 1110,
  1112, 1113, 1115, 1116, 1118, 1119, 1121, 1123, 1124, 1126, 1127, 1129, 1131, 1132, 1134, 1135, 1137, 1139, 1140, 1142, 1143, 1145, 1146, 1148, 1150,
  1151, 1153, 1154, 1156, 1158, 1159, 1161, 1162, 1164, 1165, 1167, 1169, 1170, 1172, 1173, 1175, 1177, 1178, 1180, 1181, 1183, 1184, 1186, 1188, 1189,
  1191, 1192, 1194, 1196, 1197, 1199, 1200, 1202, 1203, 1205, 1207, 1208, 1210, 1211, 1213, 1215, 1216, 1218, 1219, 1221, 1223, 1224, 1226, 1227, 1229,
  1230, 1232, 1234, 1235, 1237, 1238, 1240, 1242, 1243, 1245, 1246, 1248, 1249, 1251, 1253, 1254, 1256, 1257, 1259, 1261, 1262, 1264, 1265, 1267, 1268,
  1270, 1272, 1273, 1275, 1276, 1278, 1280, 1281, 1283, 1284, 1286, 1287, 1289, 1291, 1292, 1294, 1295, 1297, 1299, 1300, 1302, 1303, 1305, 1307, 1308,
  1310, 1311, 1313, 1314, 1316, 1318, 1319, 1321, 1322, 1324, 1326, 1327, 1329, 1330, 1332, 1333, 1335, 1337, 1338, 1340, 1341, 1343, 1345, 1346, 1348,
  1349, 1351, 1352, 1354, 1356, 1357, 1359, 1360, 1362, 1364, 1365, 1367, 1368, 1370, 1371, 1373, 1375, 1376, 1378, 1379, 1381, 1383, 1384, 1386, 1387,
  1389, 1391, 1392, 1394, 1395, 1397, 1398, 1400, 1402, 1403, 1405, 1406, 1408, 1410, 1411, 1413, 1414, 1416, 1417, 1419, 1421, 1422, 1424, 1425, 1427,
  1429, 1430, 1432, 1433, 1435, 1436, 1438, 1440, 1441, 1443, 1444, 1446, 1448, 1449, 1451, 1452, 1454, 1455, 1457, 1459, 1460, 1462, 1463, 1465, 1467,
  1468, 1470, 1471, 1473, 1475, 1476, 1478, 1479, 1481, 1482, 1484, 1486, 1487, 1489, 1490, 1492, 1494, 1495, 1497, 1498, 1500, 1501, 1503, 1505, 1506,
  1508, 1509, 1511, 1513, 1514, 1516, 1517, 1519, 1520, 1522, 1524, 1525, 1527, 1528, 1530, 1532, 1533, 1535, 1536, 1538, 1539, 1541, 1543, 1544, 1546,
  1547, 1549, 1551, 1552, 1554, 1555, 1557, 1559, 1560, 1562, 1563, 1565, 1566, 1568, 1570, 1571, 1573, 1574, 1576, 1578, 1579, 1581, 1582, 1584, 1585,
  1587, 1589, 1590, 1592, 1593, 1595, 1597, 1598, 1600, 1601, 1603, 1604, 1606, 1608, 1609, 1611, 1612, 1614, 1616, 1617, 1619, 1620, 1622, 1624, 1625,
  1627, 1628, 1630, 1631, 1633, 1635, 1636, 1638, 1639, 1641, 1643, 1644, 1646, 1647, 1649, 1650, 1652, 1654, 1655, 1657, 1658, 1660, 1662, 1663, 1665,
  1666, 1668, 1669, 1671, 1673, 1674, 1676, 1677, 1679, 1681, 1682, 1684, 1685, 1687, 1688, 1690, 1692, 1693, 1695, 1696, 1698, 1700, 1701, 1703, 1704,
  1706, 1708, 1709, 1711, 1712, 1714, 1715, 1717, 1719, 1720, 1722, 1723, 1725, 1727, 1728, 1730, 1731, 1733, 1734, 1736, 1738, 1739, 1741, 1742, 1744,
  1746, 1747, 1749, 1750, 1752, 1753, 1755, 1757, 1758, 1760, 1761, 1763, 1765, 1766, 1768, 1769, 1771, 1772, 1774, 1776, 1777, 1779, 1780, 1782, 1784,
  1785, 1787, 1788, 1790, 1792, 1793, 1795, 1796, 1798, 1799, 1801, 1803, 1804, 1806, 1807, 1809, 1811, 1812, 1814, 1815, 1817, 1818, 1820, 1822, 1823,
  1825, 1826, 1828, 1830, 1831, 1833, 1834, 1836, 1837, 1839, 1841, 1842, 1844, 1845, 1847, 1849, 1850, 1852, 1853, 1855, 1856, 1858, 1860, 1861, 1863,
  1864, 1866, 1868, 1869, 1871, 1872, 1874, 1876, 1877, 1879, 1880, 1882, 1883, 1885, 1887, 1888, 1890, 1891, 1893, 1895, 1896, 1898, 1899, 1901, 1902,
  1904, 1906, 1907, 1909, 1910, 1912, 1914, 1915, 1917, 1918, 1920, 1921, 1923, 1925, 1926, 1928, 1929, 1931, 1933, 1934, 1936, 1937, 1939, 1940, 1942,
  1944, 1945, 1947, 1948, 1950, 1952, 1953, 1955, 1956, 1958, 1960, 1961, 1963, 1964, 1966, 1967, 1969, 1971, 1972, 1974, 1975, 1977, 1979, 1980, 1982,
  1983, 1985, 1986, 1988, 1990, 1991, 1993, 1994, 1996, 1998, 1999, 2001, 2002, 2004, 2005, 2007, 2009, 2010, 2012, 2013, 2015, 2017, 2018, 2020, 2021,
  2023, 2024, 2026, 2028, 2029, 2031, 2032, 2034, 2036, 2037, 2039, 2040, 2042, 2044, 2045, 2047, 2048, 2050, 2051, 2053, 2055, 2056, 2058, 2059, 2061,
  2063, 2064, 2066, 2067, 2069, 2070, 2072, 2074, 2075, 2077, 2078, 2080, 2082, 2083, 2085, 2086, 2088, 2089, 2091, 2093, 2094, 2096, 2097, 2099, 2101,
  2102, 2104, 2105, 2107, 2109, 2110, 2112, 2113, 2115, 2116, 2118, 2120, 2121, 2123, 2124, 2126, 2128, 2129, 2131, 2132, 2134, 2135, 2137, 2139, 2140,
  2142, 2143, 2145, 2147, 2148, 2150, 2151, 2153, 2154, 2156, 2158, 2159, 2161, 2162, 2164, 2166, 2167, 2169, 2170, 2172, 2173, 2175, 2177, 2178, 2180,
  2181, 2183, 2185, 2186, 2188, 2189, 2191, 2193, 2194, 2196, 2197, 2199, 2200, 2202, 2204, 2205, 2207, 2208, 2210, 2212, 2213, 2215, 2216, 2218, 2219,
  2221, 2223, 2224, 2226, 2227, 2229, 2231, 2232, 2234, 2235, 2237, 2238, 2240, 2242, 2243, 2245, 2246, 2248, 2250, 2251, 2253, 2254, 2256, 2257, 2259,
  2261, 2262, 2264, 2265, 2267, 2269, 2270, 2272, 2273, 2275, 2277, 2278, 2280, 2281, 2283, 2284, 2286, 2288, 2289, 2291, 2292, 2294, 2296, 2297, 2299,
  2300, 2302, 2303, 2305, 2307, 2308, 2310, 2311, 2313, 2315, 2316, 2318, 2319, 2321, 2322, 2324, 2326, 2327, 2329, 2330, 2332, 2334, 2335, 2337, 2338,
  2340, 2341, 2343, 2345, 2346, 2348, 2349, 2351, 2353, 2354, 2356, 2357, 2359, 2361, 2362, 2364, 2365, 2367, 2368, 2370, 2372, 2373, 2375, 2376, 2378,
  2380, 2381, 2383, 2384, 2386, 2387, 2389, 2391, 2392, 2394, 2395, 2397, 2399, 2400, 2402, 2403, 2405, 2406, 2408, 2410, 2411, 2413, 2414, 2416, 2418,
  2419, 2421, 2422, 2424, 2425, 2427, 2429, 2430, 2432, 2433, 2435, 2437, 2438, 2440, 2441, 2443, 2445, 2446, 2448, 2449, 2451, 2452, 2454, 2456, 2457,
  2459, 2460, 2462, 2464, 2465, 2467, 2468, 2470, 2471, 2473, 2475, 2476, 2478, 2479, 2481, 2483, 2484, 2486, 2487, 2489, 2490, 2492, 2494, 2495, 2497,
  2498, 2500, 2502, 2503, 2505, 2506, 2508, 2509, 2511, 2513, 2514, 2516, 2517, 2519, 2521, 2522, 2524, 2525, 2527, 2529, 2530, 2532, 2533, 2535, 2536,
  2538, 2540, 2541, 2543, 2544, 2546, 2548, 2549, 2551, 2552, 2554, 2555, 2557, 2559, 2560, 2562, 2563, 2565, 2567, 2568, 2570, 2571, 2573, 2574, 2576,
  2578, 2579, 2581, 2582, 2584, 2586, 2587, 2589, 2590, 2592, 2593, 2595, 2597, 2598, 2600, 2601, 2603, 2605, 2606, 2608, 2609, 2611, 2613, 2614, 2616,
  2617, 2619, 2620, 2622, 2624, 2625, 2627, 2628, 2630, 2632, 2633, 2635, 2636, 2638, 2639, 2641, 2643, 2644, 2646, 2647, 2649, 2651, 2652, 2654, 2655,
  2657, 2658, 2660, 2662, 2663, 2665, 2666, 2668, 2670, 2671, 2673, 2674, 2676, 2678, 2679, 2681, 2682, 2684, 2685, 2687, 2689, 2690, 2692, 2693, 2695,
  2697, 2698, 2700, 2701, 2703, 2704, 2706, 2708, 2709, 2711, 2712, 2714, 2716, 2717, 2719, 2720, 2722, 2723, 2725, 2727, 2728, 2730, 2731, 2733, 2735,
  2736, 2738, 2739, 2741, 2742, 2744, 2746, 2747, 2749, 2750, 2752, 2754, 2755, 2757, 2758, 2760, 2762, 2763, 2765, 2766, 2768, 2769, 2771, 2773, 2774,
  2776, 2777, 2779, 2781, 2782, 2784, 2785, 2787, 2788, 2790, 2792, 2793, 2795, 2796, 2798, 2800, 2801, 2803, 2804, 2806, 2807, 2809, 2811, 2812, 2814,
  2815, 2817, 2819, 2820, 2822, 2823, 2825, 2826, 2828, 2830, 2831, 2833, 2834, 2836, 2838, 2839, 2841, 2842, 2844, 2846, 2847, 2849, 2850, 2852, 2853,
  2855, 2857, 2858, 2860, 2861, 2863, 2865, 2866, 2868, 2869, 2871, 2872, 2874, 2876, 2877, 2879, 2880, 2882, 2884, 2885, 2887, 2888, 2890, 2891, 2893,
  2895, 2896, 2898, 2899, 2901, 2903, 2904, 2906, 2907, 2909, 2910, 2912, 2914, 2915, 2917, 2918, 2920, 2922, 2923, 2925, 2926, 2928, 2930, 2931, 2933,
  2934, 2936, 2937, 2939, 2941, 2942, 2944, 2945, 2947, 2949, 2950, 2952, 2953, 2955, 2956, 2958, 2960, 2961, 2963, 2964, 2966, 2968, 2969, 2971, 2972,
  2974, 2975, 2977, 2979, 2980, 2982, 2983, 2985, 2987, 2988, 2990, 2991, 2993, 2994, 2996, 2998, 2999, 3001, 3002, 3004, 3006, 3007, 3009, 3010, 3012,
  3014, 3015, 3017, 3018, 3020, 3021, 3023, 3025, 3026, 3028, 3029, 3031, 3033, 3034, 3036, 3037, 3039, 3040, 3042, 3044, 3045, 3047, 3048, 3050, 3052,
  3053, 3055, 3056, 3058, 3059, 3061, 3063, 3064, 3066, 3067, 3069, 3071, 3072, 3074, 3075, 3077, 3078, 3080, 3082, 3083, 3085, 3086, 3088, 3090, 3091,
  3093, 3094, 3096, 3098, 3099, 3101, 3102, 3104, 3105, 3107, 3109, 3110, 3112, 3113, 3115, 3117, 3118, 3120, 3121, 3123, 3124, 3126, 3128, 3129, 3131,
  3132, 3134, 3136, 3137, 3139, 3140, 3142, 3143, 3145, 3147, 3148, 3150, 3151, 3153, 3155, 3156, 3158, 3159, 3161, 3163, 3164, 3166, 3167, 3169, 3170,
  3172, 3174, 3175, 3177, 3178, 3180, 3182, 3183, 3185, 3186, 3188, 3189, 3191, 3193, 3194, 3196, 3197, 3199, 3201, 3202, 3204, 3205, 3207, 3208, 3210,
  3212, 3213, 3215, 3216, 3218, 3220, 3221, 3223, 3224, 3226, 3227, 3229, 3231, 3232, 3234, 3235, 3237, 3239, 3240, 3242, 3243, 3245, 3247, 3248, 3250,
  3251, 3253, 3254, 3256, 3258, 3259, 3261, 3262, 3264, 3266, 3267, 3269, 3270, 3272, 3273, 3275, 3277, 3278, 3280, 3281, 3283, 3285, 3286, 3288, 3289,
  3291, 3292, 3294, 3296, 3297, 3299, 3300, 3302, 3304, 3305, 3307, 3308, 3310, 3311, 3313, 3315, 3316, 3318, 3319, 3321, 3323, 3324, 3326, 3327, 3329,
  3331, 3332, 3334, 3335, 3337, 3338, 3340, 3342, 3343, 3345, 3346, 3348, 3350, 3351, 3353, 3354, 3356, 3357, 3359, 3361, 3362, 3364, 3365, 3367, 3369,
  3370, 3372, 3373, 3375, 3376, 3378, 3380, 3381, 3383, 3384, 3386, 3388, 3389, 3391, 3392, 3394, 3395, 3397, 3399, 3400, 3402, 3403, 3405, 3407, 3408,
  3410, 3411, 3413, 3415, 3416, 3418, 3419, 3421, 3422, 3424, 3426, 3427, 3429, 3430, 3432, 3434, 3435, 3437, 3438, 3440, 3441, 3443, 3445, 3446, 3448,
  3449, 3451, 3453, 3454, 3456, 3457, 3459, 3460, 3462, 3464, 3465, 3467, 3468, 3470, 3472, 3473, 3475, 3476, 3478, 3479, 3481, 3483, 3484, 3486, 3487,
  3489, 3491, 3492, 3494, 3495, 3497, 3499, 3500, 3502, 3503, 3505, 3506, 3508, 3510, 3511, 3513, 3514, 3516, 3518, 3519, 3521, 3522, 3524, 3525, 3527,
  3529, 3530, 3532, 3533, 3535, 3537, 3538, 3540, 3541, 3543, 3544, 3546, 3548, 3549, 3551, 3552, 3554, 3556, 3557, 3559, 3560, 3562, 3563, 3565, 3567,
  3568, 3570, 3571, 3573, 3575, 3576, 3578, 3579, 3581, 3583, 3584, 3586, 3587, 3589, 3590, 3592, 3594, 3595, 3597, 3598, 3600, 3602, 3603, 3605, 3606,
  3608, 3609, 3611, 3613, 3614, 3616, 3617, 3619, 3621, 3622, 3624, 3625, 3627, 3628, 3630, 3632, 3633, 3635, 3636, 3638, 3640, 3641, 3643, 3644, 3646,
  3647, 3649, 3651, 3652, 3654, 3655, 3657, 3659, 3660, 3662, 3663, 3665, 3667, 3668, 3670, 3671, 3673, 3674, 3676, 3678, 3679, 3681, 3682, 3684, 3686,
  3687, 3689, 3690, 3692, 3693, 3695, 3697, 3698, 3700, 3701, 3703, 3705, 3706, 3708, 3709, 3711, 3712, 3714, 3716, 3717, 3719, 3720, 3722, 3724, 3725,
  3727, 3728, 3730, 3732, 3733, 3735, 3736, 3738, 3739, 3741, 3743, 3744, 3746, 3747, 3749, 3751, 3752, 3754, 3755, 3757, 3758, 3760, 3762, 3763, 3765,
  3766, 3768, 3770, 3771, 3773, 3774, 3776, 3777, 3779, 3781, 3782, 3784, 3785, 3787, 3789, 3790, 3792, 3793, 3795, 3796, 3798, 3800, 3801, 3803, 3804,
  3806, 3808, 3809, 3811, 3812, 3814, 3816, 3817, 3819, 3820, 3822, 3823, 3825, 3827, 3828, 3830, 3831, 3833, 3835, 3836, 3838, 3839, 3841, 3842, 3844,
  3846, 3847, 3849, 3850, 3852, 3854, 3855, 3857, 3858, 3860, 3861, 3863, 3865, 3866, 3868, 3869, 3871, 3873, 3874, 3876, 3877, 3879, 3880, 3882, 3884,
  3885, 3887, 3888, 3890, 3892, 3893, 3895, 3896, 3898, 3900, 3901, 3903, 3904, 3906, 3907, 3909, 3911, 3912, 3914, 3915, 3917, 3919, 3920, 3922, 3923,
  3925, 3926, 3928, 3930, 3931, 3933, 3934, 3936, 3938, 3939, 3941, 3942, 3944, 3945, 3947, 3949, 3950, 3952, 3953, 3955, 3957, 3958, 3960, 3961, 3963,
  3964, 3966, 3968, 3969, 3971, 3972, 3974, 3976, 3977, 3979, 3980, 3982, 3984, 3985, 3987, 3988, 3990, 3991, 3993, 3995, 3996, 3998, 3999, 4001, 4003,
  4004, 4006, 4007, 4009, 4010, 4012, 4014, 4015, 4017, 4018, 4020, 4022, 4023, 4025, 4026, 4028, 4029, 4031, 4033, 4034, 4036, 4037, 4039, 4041, 4042,
  4044, 4045, 4047, 4048, 4050, 4052, 4053, 4055, 4056, 4058, 4060, 4061, 4063, 4064, 4066, 4068, 4069, 4071, 4072, 4074, 4075, 4077, 4079, 4080, 4082,
  4083, 4085, 4087, 4088, 4090, 4091, 4093, 4094, 4096, 4098, 4099, 4101, 4102, 4104, 4106, 4107, 4109, 4110, 4112, 4113, 4115, 4117, 4118, 4120, 4121,
  4123, 4125, 4126, 4128, 4129, 4131, 4132, 4134, 4136, 4137, 4139, 4140, 4142, 4144, 4145, 4147, 4148, 4150, 4152, 4153, 4155, 4156, 4158, 4159, 4161,
  4163, 4164, 4166, 4167, 4169, 4171, 4172, 4174, 4175, 4177, 4178, 4180, 4182, 4183, 4185, 4186, 4188, 4190, 4191, 4193, 4194, 4196, 4197, 4199, 4201,
  4202, 4204, 4205, 4207, 4209, 4210, 4212, 4213, 4215, 4217, 4218, 4220, 4221, 4223, 4224, 4226, 4228, 4229, 4231, 4232, 4234, 4236, 4237, 4239, 4240,
  4242, 4243, 4245, 4247, 4248, 4250, 4251, 4253, 4255, 4256, 4258, 4259, 4261, 4262, 4264, 4266, 4267, 4269, 4270, 4272, 4274, 4275, 4277, 4278, 4280,
  4281, 4283, 4285, 4286, 4288, 4289, 4291, 4293, 4294, 4296, 4297, 4299, 4301, 4302, 4304, 4305, 4307, 4308, 4310, 4312, 4313, 4315, 4316, 4318, 4320,
  4321, 4323, 4324, 4326, 4327, 4329, 4331, 4332, 4334, 4335, 4337, 4339, 4340, 4342, 4343, 4345, 4346, 4348, 4350, 4351, 4353, 4354, 4356, 4358, 4359,
  4361, 4362, 4364, 4365, 4367, 4369, 4370, 4372, 4373, 4375, 4377, 4378, 4380, 4381, 4383, 4385, 4386, 4388, 4389, 4391, 4392, 4394, 4396, 4397, 4399,
  4400, 4402, 4404, 4405, 4407, 4408, 4410, 4411, 4413, 4415, 4416, 4418, 4419, 4421, 4423, 4424, 4426, 4427, 4429, 4430, 4432, 4434, 4435, 4437, 4438,
  4440, 4442, 4443, 4445, 4446, 4448, 4449, 4451, 4453, 4454, 4456, 4457, 4459, 4461, 4462, 4464, 4465, 4467, 4469, 4470, 4472, 4473, 4475, 4476, 4478,
  4480, 4481, 4483, 4484, 4486, 4488, 4489, 4491, 4492, 4494, 4495, 4497, 4499, 4500, 4502, 4503, 4505, 4507, 4508, 4510, 4511, 4513, 4514, 4516, 4518,
  4519, 4521, 4522, 4524, 4526, 4527, 4529, 4530, 4532, 4533, 4535, 4537, 4538, 4540, 4541, 4543, 4545, 4546, 4548, 4549, 4551, 4553, 4554, 4556, 4557,
  4559, 4560, 4562, 4564, 4565, 4567, 4568, 4570, 4572, 4573, 4575, 4576, 4578, 4579, 4581, 4583, 4584, 4586, 4587, 4589, 4591, 4592, 4594, 4595, 4597,
  4598, 4600, 4602, 4603, 4605, 4606, 4608, 4610, 4611, 4613, 4614, 4616, 4617, 4619, 4621, 4622, 4624, 4625, 4627, 4629, 4630, 4632, 4633, 4635, 4637,
  4638, 4640, 4641, 4643, 4644, 4646, 4648, 4649, 4651, 4652, 4654, 4656, 4657, 4659, 4660, 4662, 4663, 4665, 4667, 4668, 4670, 4671, 4673, 4675, 4676,
  4678, 4679, 4681, 4682, 4684, 4686, 4687, 4689, 4690, 4692, 4694, 4695, 4697, 4698, 4700]

theorem packing_gap_check : gapCheck 1000000 2965 = true := by
  have hlen : gapSums.length = 2965 := by decide +kernel
  have hc : certifiedGaps 1000000 0 gapSums = true := by decide +kernel
  apply (gapCheck_spec 1000000 2965).mpr
  intro k hk hK
  have hj : k - 1 < gapSums.length := by omega
  have he : 0 + (k - 1) + 1 = k := by omega
  simpa only [he] using certifiedGaps_spec 1000000 gapSums 0 hc (k - 1) hj

theorem slope_gap :
    (3 * 1000000 + 1 : ℕ) ^ 2301 < 1000000 ^ 2301 * 2 ^ 3647 := by
  have h : npowBinRec 2301 (3000001 : ℕ) <
      npowBinRec 2301 (1000000 : ℕ) * npowBinRec 3647 (2 : ℕ) := by decide +kernel
  simpa only [npowBinRec_eq_pow] using h

theorem firstSum_2966 : CycleHeightGap.firstSum 2966 = 4701 := by
  have h : Nat.log2 (npowBinRec 2966 (3 : ℕ)) + 1 = 4701 := by decide +kernel
  simpa only [npowBinRec_eq_pow, CycleHeightGap.firstSum] using h

/-- The first still-admissible pair for this necessary bound. This is an
arithmetic survivor, not an integral cycle or a claim of its existence. -/
theorem packing_allows_2966_4701 : PackingBound 1000000 2966 4701 := by
  have h : 1000000 * npowBinRec (6 * 4701) (2 : ℕ) <
      (1000000 + 2 * 2966) * npowBinRec (6 * 2966) (3 : ℕ) := by decide +kernel
  simpa only [PackingBound, npowBinRec_eq_pow] using h

#print axioms packing_gap_check
#print axioms gap_of_lower_exponent
#print axioms certifiedGaps_spec
#print axioms slope_gap
#print axioms firstSum_2966
#print axioms packing_allows_2966_4701

end CollatzConjecture.MillionCycleArithmetic

/-!
# The unconditional million-state frontier for NoNontrivialCycle

Every hypothetical nontrivial integral cycle reduces to a primitive word with
at least 2966 odd states, each above one million. The strengthened packing
bound holds at every period and fixes the exponent sum through 31500000.
The final equivalence retains all previously checked restrictions and connects
these new necessary conditions to the original NoNontrivialCycle obligation.
-/

namespace CollatzConjecture.CycleFrontierMillion

open BinaryAlphabet PrimitiveCycleReduction CycleCounterexampleReduction

theorem lowConverges : CycleHeightGap.LowConverges 1000000 :=
  FiniteConvergenceMillion.reachesOne_le_million

theorem nontrivial_phase_above_million (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (i : Fin w.length) : 1000000 < phaseHeight w i :=
  CyclePackingFrontier.nontrivial_phase_above lowConverges w hpos hd hi hne i

theorem nontrivial_packing_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1) :
    1000000 * 2 ^ (6 * w.sum) < (1000000 + 2 * w.length) * 3 ^ (6 * w.length) :=
  CyclePackingFrontier.nontrivial_packing_bound (by decide) lowConverges w hpos hp hd hi hne

/-- No primitive or word-power hypothesis is needed for this length exclusion. -/
theorem root_length_le_2965 (w : List ℕ) (hlen : w.length ≤ 2965)
    (hpos : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : cycleRoot w = 1 :=
  CyclePackingFrontier.root_eq_one_of_gapCheck (by decide) lowConverges
    MillionCycleArithmetic.packing_gap_check w hlen hpos hd hi

theorem nontrivial_length_ge_2966 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 2966 ≤ w.length := by
  by_contra! hshort
  exact hne (root_length_le_2965 w (by omega) hpos hd hi)

theorem nontrivial_sum_eq_firstSum (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hne : cycleRoot w ≠ 1)
    (hk : w.length ≤ 31500000) : w.sum = CycleHeightGap.firstSum w.length := by
  apply PackedCycleCounterexamples.sum_eq_firstSum_of_multiplier
  · exact_mod_cast sub_pos.mp hd
  · exact CyclePackingFrontier.multiplier_lt_two (by omega)
      (nontrivial_packing_bound w hpos hp hd hi hne)

theorem nontrivial_multiplier_bound (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    1000000 ^ w.length * 2 ^ w.sum ≤ (3 * 1000000 + 1 : ℕ) ^ w.length := by
  have hbad : ¬ReachesOne (cycleValue w) := by
    intro hr
    exact hne (PeriodicStateConvergence.cycleRoot_eq_one_of_reachesOne_cycleValue hpos hd hi hr)
  exact CycleHeightGap.closed_affine_multiplier_bound lowConverges
    (affineWord_of_integral_root hd hi) hpos (cycleValue_pos hd hi) hbad

theorem nontrivial_sum_ratio (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 2301 * w.sum < 3647 * w.length := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  exact exponent_sum_lt_of_gap 1000000 2301 3647 w.length w.sum
    (List.length_pos_iff.mpr hw) (nontrivial_multiplier_bound w hpos hd hi hne)
    MillionCycleArithmetic.slope_gap

theorem nontrivial_one_density (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 955 * w.length < 2301 * w.count 1 := by
  have hm := twice_length_le_sum_add_count_one w hpos
  have hs := nontrivial_sum_ratio w hpos hd hi hne
  omega

theorem nontrivial_count_one_ge_1231 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 1231 ≤ w.count 1 := by
  have hk := nontrivial_length_ge_2966 w hpos hd hi hne
  have hc := nontrivial_one_density w hpos hd hi hne
  omega

theorem root_eq_one_of_count_one_le_1230 (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hcount : w.count 1 ≤ 1230) : cycleRoot w = 1 := by
  by_contra hne
  have hc := nontrivial_count_one_ge_1231 w hpos hd hi hne
  omega

structure MillionCounterexample (w : List ℕ) : Prop
    extends PackedCycleCounterexamples.PackedCounterexample w where
  length_ge_million : 2966 ≤ w.length
  phase_above_million : ∀ i : Fin w.length, 1000000 < phaseHeight w i
  packing_bound_million :
    1000000 * 2 ^ (6 * w.sum) < (1000000 + 2 * w.length) * 3 ^ (6 * w.length)
  unique_sum_million : w.length ≤ 31500000 → w.sum = CycleHeightGap.firstSum w.length
  multiplier_bound_million :
    1000000 ^ w.length * 2 ^ w.sum ≤ (3 * 1000000 + 1 : ℕ) ^ w.length
  sum_ratio_million : 2301 * w.sum < 3647 * w.length
  one_density_million : 955 * w.length < 2301 * w.count 1
  count_one_ge_million : 1231 ≤ w.count 1

theorem million_of_counterexample (w : List ℕ) (hw : Counterexample w) :
    MillionCounterexample w where
  toPackedCounterexample := PackedCycleCounterexamples.packed_of_counterexample w hw
  length_ge_million :=
    nontrivial_length_ge_2966 w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial
  phase_above_million :=
    nontrivial_phase_above_million w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial
  packing_bound_million :=
    nontrivial_packing_bound w hw.exponents_pos hw.primitive hw.denominator_pos hw.integral hw.nontrivial
  unique_sum_million :=
    nontrivial_sum_eq_firstSum w hw.exponents_pos hw.primitive hw.denominator_pos hw.integral hw.nontrivial
  multiplier_bound_million :=
    nontrivial_multiplier_bound w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial
  sum_ratio_million :=
    nontrivial_sum_ratio w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial
  one_density_million :=
    nontrivial_one_density w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial
  count_one_ge_million :=
    nontrivial_count_one_ge_1231 w hw.exponents_pos hw.denominator_pos hw.integral hw.nontrivial

theorem exists_million_counterexample (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) :
    ∃ u : List ℕ, u.length ≤ w.length ∧ cycleRoot u = cycleRoot w ∧ MillionCounterexample u := by
  obtain ⟨u, hul, hur, hu⟩ := exists_reduced_counterexample w hpos hd hi hne
  exact ⟨u, hul, hur, million_of_counterexample u hu⟩

theorem noNontrivialCycle_iff_no_million_counterexample :
    NoNontrivialCycle ↔ ¬∃ w : List ℕ, MillionCounterexample w := by
  constructor
  · intro hc ⟨w, hw⟩
    exact (noNontrivialCycle_iff_no_reduced_counterexample.mp hc)
      ⟨w, hw.toPackedCounterexample.toCounterexample⟩
  · intro hn
    apply noNontrivialCycle_iff_no_reduced_counterexample.mpr
    rintro ⟨w, hw⟩
    exact hn ⟨w, million_of_counterexample w hw⟩

#print axioms lowConverges
#print axioms root_length_le_2965
#print axioms nontrivial_phase_above_million
#print axioms nontrivial_packing_bound
#print axioms nontrivial_sum_eq_firstSum
#print axioms nontrivial_sum_ratio
#print axioms nontrivial_one_density
#print axioms root_eq_one_of_count_one_le_1230
#print axioms exists_million_counterexample
#print axioms noNontrivialCycle_iff_no_million_counterexample

end CollatzConjecture.CycleFrontierMillion
