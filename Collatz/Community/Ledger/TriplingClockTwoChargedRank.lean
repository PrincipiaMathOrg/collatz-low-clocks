import Mathlib
import Collatz.Community.Ledger.TriplingClockTwoChargedTreeBase
import Collatz.Community.Ledger.TriplingTowerForkRoute
import Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseTwo
import Collatz.Community.Ledger.TriplingClockThirteenParentBudget
import Collatz.Ledger.TriplingEarlySignedCutoff

/-! # The clock-2 profile (0,3) and the whole clock 13 at one rank

`rank2 W n = max (TriplingClockThirteenJointRank.rank W n) (343 n if n % 72 = 55 else 0)`.

* `TriplingClockTwoChargedTree.certificate`: a cover tree of every integer at least two whose
  leaves pass `check2` with constant 38 (the tree of `TriplingInitialInterval38` with the 472
  leaves that called a gate in 55 mod 72 replaced; 3,851 leaves). Its first chunks are in
  `TriplingClockTwoChargedTreeBase`.
* `TriplingClockTwoChargedWhole.interval`: the 38-interval at `rank2 W`.
* `TriplingClockTwoChargedWhole.clockTwoPhaseThree`: for every admitted parent `B` with
  `27 B = 1 + 4 v`, `v` odd (that is `B = 55 + 72 k`, every `k`), agreement below `B` at
  `rank2 W` gives `P B ↔ P (9 B - 1)`: both `B` and `9 B - 1` are under `rank2 W B / 38`.
* `TriplingClockTwoChargedWhole.clockThirteen`: every clock-13 profile at the same rank. It is
  the proof of `TriplingWholeClockThirteenJoint.agreement` with the gate test also avoiding
  55 mod 72; two row arms and seven leaves of the depth-zero phase-two chain are replaced.
* `TriplingClockTwoChargedWhole.charged_parent`: the mechanism, free of clocks. -/

namespace CollatzConjecture.TriplingClockTwoChargedTree
open TriplingIntervalChargedExcept TriplingClockThirteenJointTree

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

private def p88 : Tree := decode [86,166,634,0,0,144,151,0,720,0,533,697,577,0,721,0,459,570,0,0,0,5,63,1,0,0,
141,635,420,0,636,0,414,0,5,5,43,5,1,43,1,367,367,479,686,0,0,0,0,621,0,0,736,578,0,734,0,726,5,399,43,1,43,5,
399,1,0,644,401,401,0,0,0,0,724,0,0,0,0,0,12,0]
private theorem v88 : ok p88 1215 10368 := by decide +kernel
private def p90 : Tree := decode [80,670,29,5,137,1,137,29,5,1,0,5,137,29,1,29,5,137,1,0,0,137,29,5,1,5,137,29,
1,0,29,5,137,1,137,29,5,1,0,0,0,0,0,224,637,224,0,224,294,5,24,1,0,224,0,0,0,294,5,24,1,0,638,294,5,24,1,439,0,
0,434,0,728,334,0,708,334,0,671,0,0,0,703,672,694,0,0,0,0,91,0,603,112,0,5,24,501,664,0,378,378,5,5,24,1,0,0,0,
229,656,0,0,172,645,0,0,1,0,0,0]
private theorem v90 : ok p90 6399 20736 := by decide +kernel
private def p91 : Tree := decode [15,10,10,5,1,5,10,10,1,0,10,5,10,1,10,10,5,1,0,0,5,10,10,1,10,5,10,1,0,10,10,
5,1,5,10,10,1,0,0,0,10,5,10,1,10,10,5,1,0,5,10,10,1,10,5,10,1,0,0,10,10,5,1,5,10,10,1,0,10,5,10,1,415,0,0,0,0,
0]
private theorem v91 : ok p91 16767 20736 := by decide +kernel
private def p89 : Tree := .two p90 p91
private theorem v89 : ok p89 6399 10368 := two v90 v91
private def p87 : Tree := .two p88 p89
private theorem v87 : ok p87 1215 5184 := two v88 v89
private def p92 : Tree := decode [11,30,159,705,315,0,318,0,0,99,48,0,0,0,412,493,0,558,445,611,0,0,594,421,0,
0,416,579,0,0,0,715,212,0,163,709,0,58,580,661,485,0,0,0,0,49,702,0,0,0,0,646,23,5,639,1,729,651,0,0,0,5,23,5,
5,23,1,1,5,23,5,1,5,23,1,0,0,23,5,5,23,1,5,1,581,23,5,652,1,0,0,628,170,0,0,0,717,545,422,0,604,0,0,23,5,375,1,
730,0,368,23,5,375,1,0,0,0,622,23,5,5,23,1,5,1,0,177,167,0,0,0,0,0,0,0]
private theorem v92 : ok p92 3807 5184 := by decide +kernel
private def p86 : Tree := .two p87 p92
private theorem v86 : ok p86 1215 2592 := two v87 v92
private def p93 : Tree := decode [111,159,0,48,99,0,0,30,0,23,58,77,0,157,163,0,220,525,1,0,53,49,0,0,105,302,
0,66,0,0,76,71,0,0,0,0,11,0,12,63,43,141,220,141,1,125,140,0,0,0,0,0,10,10,10,10,284,1,1,85,0,82,27,0,27,0,0,
284,10,10,1,10,10,1,0,10,10,10,284,10,1,1,0,15,0,29,24,0,0,0,0]
private theorem v93 : ok p93 2079 2592 := by decide +kernel
private def p84 : Tree := .three p85 p86 p93
private theorem v84 : ok p84 351 864 := three v85 v86 v93
private def p94 : Tree := decode [19,45,42,0,129,147,146,0,0,169,0,0,14,0,37,149,101,101,0,280,0,0,0,260,220,
16,16,1,262,0,0,273,259,263,0,0,0,340,0,16,16,220,1,0,0,0,0,149,133,101,101,0,0,0,37,0,16,0,14,42,45,0,169,129,
146,147,0,0,0,0,0,0,19,0,19,553,5,16,1,35,26,0,0,351,0,727,559,16,5,357,1,0,0,84,79,0,5,357,16,1,0,529,0,0,0,
534,133,0,133,133,133,571,0,0,133,0,0,0,37,0,0,169,623,0,42,45,0,0,14,0,14,146,147,0,129,0,665,0,45,42,0,0,0,5,
1,0,0,1]
private theorem v94 : ok p94 783 864 := by decide +kernel
private def p83 : Tree := .two p84 p94
private theorem v83 : ok p83 351 432 := two v84 v94
private def p73 : Tree := .three p74 p78 p83
private theorem v73 : ok p73 63 144 := three v74 v78 v83
private def p96 : Tree := decode [3,19,3,3,657,79,84,0,0,647,0,505,3,323,3,3,1,3,1,55,168,0,0,666,0,0,0,3,323,
3,3,1,3,1,319,379,0,0,262,0,260,0,273,259,263,0,0,0,35,26,0,530,0,0,0,658,0,1,678,640,0,45,42,0,0,14,0,3,3,1,0,
0,3,1,3,3,19,3,127,3,1,3,3,127,1,0,0,3,1,1]
private theorem v96 : ok p96 111 288 := by decide +kernel
private def p98 : Tree := decode [29,24,0,15,3,127,3,1,3,127,3,1,238,253,0,243,0,0,0,127,3,3,1,0,27,27,82,0,0,
3,127,3,1,85,0,0,0,400,0,0,0,12,3,127,3,1,125,140,0,0,43,0,63,0,0,0,127,3,3,1,11,0,0,11,3,0,3,3,24,0,0,3,0,0,3,
24,3,0,3,0,0,11,3,0,0,1]
private theorem v98 : ok p98 255 864 := by decide +kernel
private def p99 : Tree := decode [3,11,0,3,3,3,24,0,0,0,0,3,24,3,0,0,3,0,3,11,0,0,11,30,99,48,0,3,153,3,1,0,0,
3,3,153,1,66,0,53,49,0,526,77,58,0,0,0,0,71,76,0,0,23,0,0,0,29,24,0,15,400,82,27,0,27,0,85,3,3,3,153,3,1,1,0,0,
153,3,3,1,3,3,153,1,153,3,3,1,253,238,0,243,0,0,0,0,0,0,0,0,12,43,3,153,3,1,0,63,0,0,0,0,1]
private theorem v99 : ok p99 543 864 := by decide +kernel
private def p100 : Tree := decode [3,3,24,3,0,0,0,11,3,0,0,3,11,0,452,0,24,3,0,3,0,3,0,3,11,0,0,1]
private theorem v100 : ok p100 831 864 := by decide +kernel
private def p97 : Tree := .three p98 p99 p100
private theorem v97 : ok p97 255 288 := three v98 v99 v100
private def p95 : Tree := .two p96 p97
private theorem v95 : ok p95 111 144 := two v96 v97
private def p43 : Tree := .three p44 p73 p95
private theorem v43 : ok p43 15 48 := three v44 v73 v95
private def p102 : Tree := decode [255]
private theorem v102 : ok p102 31 144 := by decide +kernel
private def p106 : Tree := decode [19,81,331,165,165,396,165,1,1,653,152,152,1,152,152,1,152,152,1,372,78,0,
152,1,372,78,78,0,78,0,78,0,78,0,78,78,78,78,78,78,78,78,1,1,1,0,0,0,1,691,506,0,26,35,0,0,107,0,396,165,165,1,
331,165,1,35,26,0,641,0,107,0,1,0,0,14,42,45,0,150,0,0,0,0]
private theorem v106 : ok p106 79 2592 := by decide +kernel
private def p108 : Tree := decode [11,723,94,94,1,572,522,648,0,612,0,235,0,0,307,307,0,718,368,0,465,326,0,
326,624,0,0,0,0,0,361,241,679,359,275,1,275,629,359,1,0,0,170,275,303,303,1,613,0,0,0,0,0,0,160,614,160,160,1,
160,48,0,160,0,1,30,0,0,0]
private theorem v108 : ok p108 1375 5184 := by decide +kernel
private def p109 : Tree := decode [15,502,688,0,427,714,0,0,0,172,692,0,97,711,97,1,229,698,0,0,0,687,112,0,0,
207,207,0,207,207,0,207,0,0,91,0,0,80,290,423,0,739,0,290,290,453,0,0,0,560,97,189,97,1,0,554,0,0,0,0,0,8,8,
494,1,162,8,8,1,8,162,8,1,0,8,8,162,1,162,8,8,1,0,0,0,8,86,8,1,8,8,86,1,0,166,8,162,8,1,0,0,151,144,0,232,246,
0,0,8,162,8,1,8,8,162,1,0,0,0,0,12,0,0]
private theorem v109 : ok p109 3967 5184 := by decide +kernel
private def p107 : Tree := .two p108 p109
private theorem v107 : ok p107 1375 2592 := two v108 v109
private def p105 : Tree := .two p106 p107
private theorem v105 : ok p105 79 1296 := two v106 v107
private def p110 : Tree := decode [97,615,0,8,0,160,30,0,36,36,360,36,36,36,1,1,360,36,36,1,1,278,0,94,0,0,11,
0,0,19,236,36,36,1,14,0,14,36,36,36,1,36,236,1,0,36,1,36,36,36,236,1,81,0,81,36,236,36,1,0,1,0,0,0]
private theorem v110 : ok p110 511 1296 := by decide +kernel
private def p112 : Tree := decode [14,150,45,42,0,0,0,20,20,20,731,20,20,1,1,546,20,20,1,20,20,1,1,81,0,0,19,
0]
private theorem v112 : ok p112 943 2592 := by decide +kernel
private def p114 : Tree := decode [8,8,8,8,187,1,1,8,86,8,1,8,8,1,0,8,187,8,8,1,8,1,246,232,0,151,144,0,0,0,0,
187,8,8,1,8,8,1,8,8,187,8,1,8,1,0,8,8,8,187,1,187,8,8,1,0,8,1,0,0,12,0,80,189,0,91,122,0,229,392,0,174,174,174,
174,174,561,97,97,1,97,97,1,97,97,1,0,0,0,0,0,0,172,250,0,0,112,210,0,0,0,0,15,95,0,0,0]
private theorem v114 : ok p114 2239 5184 := by decide +kernel
private def p115 : Tree := decode [11,30,20,20,161,1,20,160,1,0,94,20,161,20,20,1,20,20,161,1,1,303,170,0,20,
20,161,20,1,1,0,20,161,20,1,361,20,1,181,0,0,235,20,278,20,161,20,1,1,0,177,167,0,0,20,20,161,20,1,278,1,307,0,
0,0,0,0,0]
private theorem v115 : ok p115 4831 5184 := by decide +kernel
private def p113 : Tree := .two p114 p115
private theorem v113 : ok p113 2239 2592 := two v114 v115
private def p111 : Tree := .two p112 p113
private theorem v111 : ok p111 943 1296 := two v112 v113
private def p104 : Tree := .three p105 p110 p111
private theorem v104 : ok p104 79 432 := three v105 v110 v111
private def p118 : Tree := decode [11,2,2,2,2,47,2,1,2,2,466,1,0,48,394,0,0,1,30,0,2,1,2,2,710,682,177,167,0,
595,235,0,0,0,0,94,0,1,0,2,2,1,0,189,80,0,210,112,0,390,2,2,1,0,91,122,0,0,0,15,95,0,0,12,2,208,2,2,1,2,1,2,2,
2,208,2,1,1,0,2,208,2,1,2,2,1,2,2,2,208,1,2,1,0,0,166,2,2,385,1,0,86,86,0,2,86,2,1,0,0,2,2,208,2,1,2,1,232,246,
0,144,151,0,0,0,0,0,0,0,0]
private theorem v118 : ok p118 223 2592 := by decide +kernel
private def p119 : Tree := decode [107,35,26,0,722,2,2,1,2,2,1,0,0,79,84,0,183,377,339,316,0,0,328,0,0,2,2,1,0,
173,0,281,2,297,264,0,186,186,0,186,186,0,0,0,404,2,2,1,642,0,695,404,2,2,1,0,0,689,690,0,0,0,55,55,55,0,0,55,
55,0,0,168,0,0,2,1,0,2,2,2,2,2,625,1,2,1,1,325,0,0,0,0,81,0,2,14,362,0,2,1,0,19,0]
private theorem v119 : ok p119 1519 2592 := by decide +kernel
private def p117 : Tree := .two p118 p119
private theorem v117 : ok p117 223 1296 := two v118 v119
private def p120 : Tree := decode [2]
private theorem v120 : ok p120 655 1296 := by decide +kernel
private def p122 : Tree := decode [12,86,385,166,0,0,716,151,144,0,0,2,2,182,2,2,1,1,0,0,2,2,182,1,2,2,1,2,182,
2,2,1,2,1,0,2,2,2,2,605,2,1,1,2,1,0,0,0,95,15,0,80,189,0,122,91,0,112,210,0,172,250,0,390,2,2,1,0,0,0,0,0,0,11,
235,352,0,177,167,0,0,2,2,2,182,2,1,1,352,0,0,662,181,0,2,2,182,1,2,2,1,2,182,2,2,1,2,1,0,0,0,94,0,30,47,47,0,
47,0,47,0,47,2,47,2,1,0,2,2,47,1,47,2,2,1,0,0,0,315,587,428,0,0,318,0,0,48,394,0,0,2,2,1,0,0,0,0]
private theorem v122 : ok p122 1087 2592 := by decide +kernel
private def p123 : Tree := decode [19,81,2,2,2,2,480,1,1,26,35,0,0,107,0,562,0,0,14,362,0,0,0]
private theorem v123 : ok p123 2383 2592 := by decide +kernel
private def p121 : Tree := .two p122 p123
private theorem v121 : ok p121 1087 1296 := two v122 v123
private def p116 : Tree := .three p117 p120 p121
private theorem v116 : ok p116 223 432 := three v117 v120 v121
private def p126 : Tree := decode [81,107,247,247,28,103,28,1,1,247,247,1,630,0,486,0,313,348,0,0,26,35,0,0,0,
173,304,304,279,1,304,725,1,0,7,7,7,7,1,325,7,103,7,1,7,7,1,0,7,279,7,1,7,186,7,1,297,264,0,0,0,279,7,7,1,0,
281,0,0,1,0,0,0,14,150,42,45,0,0,0,0,19,0]
private theorem v126 : ok p126 367 2592 := by decide +kernel
private def p128 : Tree := decode [95,15,0,189,80,0,108,103,28,28,1,108,1,108,108,1,250,172,0,0,112,210,0,0,
122,91,0,0,0,0,139,87,67,0,0,12,0,12,86,381,166,0,0,582,151,144,0,0,213,213,0,213,0,213,213,0,103,28,28,1,0,0,
631,424,0,28,28,103,1,0,446,0,0,0,0,139,139,1,515,28,28,1,28,103,28,1,28,28,67,87,0,1,1,0,0,573,191,191,1,191,
67,87,0,191,1,659,191,191,1,1,139,0,12,0,1,0]
private theorem v128 : ok p128 1663 5184 := by decide +kernel
private def p129 : Tree := decode [115,94,0,242,30,0,0,30,47,47,47,0,0,373,0,337,0,0,386,289,0,170,295,0,241,
299,288,0,0,0,292,181,0,0,0,94,0,0,94,115,115,103,28,28,1,1,181,0,115,28,103,28,1,115,1,115,115,28,28,103,1,1,
0,0,167,177,0,115,28,28,103,1,115,1,0,535,0,0,0,30,242,28,242,28,1,242,1,0,0,1,11,0]
private theorem v129 : ok p129 4255 5184 := by decide +kernel
private def p127 : Tree := .two p128 p129
private theorem v127 : ok p127 1663 2592 := two v128 v129
private def p125 : Tree := .two p126 p127
private theorem v125 : ok p125 367 1296 := two v126 v127
private def p131 : Tree := decode [30,47,47,47,0,47,47,0,1,47,0,373,0,337,0,0,94,181,292,0,288,299,0,241,0,295,
170,0,0,0,289,516,177,167,0,0,0,0,0,0,11,0,12,87,67,0,300,300,67,87,0,300,1,1,67,87,0,87,67,0,1,67,87,0,87,67,
0,1,139,0,0,15,95,0,108,0,0,0]
private theorem v131 : ok p131 799 2592 := by decide +kernel
private def p134 : Tree := decode [150,45,42,0,0,14,0]
private theorem v134 : ok p134 2095 10368 := by decide +kernel
private def p136 : Tree := decode [81]
private theorem v136 : ok p136 7279 20736 := by decide +kernel
private def p138 : Tree := decode [7,7,0,7,7,7,7,1,7,7,7,1,0,0,0,79,84,0,183,226,402,402,1,0,0,173,0,0,107,26,
35,0,626,226,226,1,563,226,1,0,0,0,154,154,154,344,1,154,154,344,154,1,154,1,1,588,1]
private theorem v138 : ok p138 17647 62208 := by decide +kernel
private def p139 : Tree := decode [107,332,123,123,123,123,673,1,1,123,1,35,26,0,0,0,7,7,7,7,7,1,1,7,7,1,7,7,7,
7,1,7,7,1,7,1,0,123,123,738,123,1,332,1,84,79,0,0,173,0,0,0]
private theorem v139 : ok p139 38383 62208 := by decide +kernel
private def p140 : Tree := decode [84,79,0,495,131,131,1,131,131,536,1,131,1,0,173,0,7,7,0,7,7,7,7,1,7,7,7,1,7,
1,0,0,0,107,26,35,0,131,131,387,131,1,387,1,0,0,0]
private theorem v140 : ok p140 59119 62208 := by decide +kernel
private def p137 : Tree := .three p138 p139 p140
private theorem v137 : ok p137 17647 20736 := three v138 v139 v140
private def p135 : Tree := .two p136 p137
private theorem v135 : ok p135 7279 10368 := two v136 v137
private def p133 : Tree := .two p134 p135
private theorem v133 : ok p133 2095 5184 := two v134 v135
private def p141 : Tree := decode [19]
private theorem v141 : ok p141 4687 5184 := by decide +kernel
private def p132 : Tree := .two p133 p141
private theorem v132 : ok p132 2095 2592 := two v133 v141
private def p130 : Tree := .two p131 p132
private theorem v130 : ok p130 799 1296 := two v131 v132
private def p143 : Tree := decode [19,225,81,0,230,230,440,230,1,81,225,0,1,225,310,225,1,81,0,1,42,45,0,150,0,
14,0,0,0]
private theorem v143 : ok p143 1231 2592 := by decide +kernel
private def p144 : Tree := decode [11,33,33,33,230,33,33,1,1,310,33,33,1,295,170,0,288,299,0,241,0,0,292,181,0,
0,289,386,0,0,94,0,0,1,0,108,172,250,0,392,229,0,174,365,108,108,1,0,0,0,112,210,0,0,108,1,33,108,91,122,0,1,0,
80,189,0,0,95,15,0,0,12,139,381,33,1,166,0,86,33,86,1,86,86,0,0,0,33,33,33,139,1,139,1,151,144,0,232,246,0,0,0,
0,33,33,87,1,87,33,1,33,87,33,33,1,87,1,0,67,33,33,33,67,1,1,365,67,67,1,67,67,1,0,0,0,0,0,0]
private theorem v144 : ok p144 2527 2592 := by decide +kernel
private def p142 : Tree := .two p143 p144
private theorem v142 : ok p142 1231 1296 := two v143 v144
private def p124 : Tree := .three p125 p130 p142
private theorem v124 : ok p124 367 432 := three v125 v130 v142
private def p103 : Tree := .three p104 p116 p124
private theorem v103 : ok p103 79 144 := three v104 v116 v124
private def p147 : Tree := decode [95,15,0,80,209,0,38,38,38,38,38,38,38,38,496,1,38,1,38,38,1,38,38,1,1,472,0,
1,38,1,0,0,388,327,0,18,18,18,18,18,18,18,353,18,1,1,1,1,18,18,353,18,18,1,18,18,1,1,18,18,1,380,393,0,0,0,0,
12,0,0,89,89,89,447,89,1,1,30,321,674,48,0,0,0,0,11,0,0,11,89,0,38,12,18,0,0,0,12,18,0,15,95,0,112,335,0,117,
117,117,117,38,38,38,460,38,1,1,0,0,0,0,0,91,122,0,0,80,209,0,0,0,0,11,89,0,0,1]
private theorem v147 : ok p147 127 864 := by decide +kernel
private def p148 : Tree := decode [6,14,150,45,42,0,0,0,6,1,6,6,6,26,0,0,6,0,0,6,26,6,0,6,0,0,6,0,6,6,6,26,6,0,
0,0,0,1,6,0,6,6,26,6,0,6,0,6,0,0,0,448,6,6,1,35,26,0,0,107,0,6,660,6,1,0,81,0,1,0,19,0]
private theorem v148 : ok p148 559 864 := by decide +kernel
private def p146 : Tree := .two p147 p148
private theorem v146 : ok p146 127 432 := two v147 v148
private def p150 : Tree := decode [19,81,461,6,190,6,1,281,0,0,740,173,0,0,107,26,35,0,6,6,190,1,0,0,0,0,190,6,
0,429,190,6,0,1,6,190,0,6,26,0,6,0,6,0,6,0,6,0,6,190,0,1,1,6,14,150,45,42,0,0,0,6,6,1,6,1,0,0]
private theorem v150 : ok p150 271 864 := by decide +kernel
private def p151 : Tree := decode [18,12,0,148,15,95,0,0,0,11,89,0,0,89,11,0,12,18,0,95,15,0,80,454,0,91,122,0,
148,148,117,684,0,696,0,1,0,0,0,0,0,15,95,0,122,91,0,148,510,148,1,148,148,1,0,209,80,0,0,0,735,18,18,511,1,
430,481,0,0,589,0,0,596,732,0,737,616,18,523,18,1,0,0,0,0,564,733,0,0,18,470,18,1,18,18,1,393,380,0,0,0,327,
388,0,0,12,0,0,89,89,699,94,0,712,48,0,321,0,30,0,0,1,11,0,0,1]
private theorem v151 : ok p151 703 864 := by decide +kernel
private def p149 : Tree := .two p150 p151
private theorem v149 : ok p149 271 432 := two v150 v151
private def p152 : Tree := decode [308,19,6,6,6,26,0,6,0,0,6,0,0,6,0,0,11,89,0,441,15,0,209,80,0,335,112,0,117,
117,117,132,409,132,1,117,0,0,0,0,0,132,132,1,91,467,0,0,0,0,18,12,0,0,0,0,80,209,0,91,122,0,132,419,132,1,132,
132,1,0,0,15,95,0,0,12,18,0,0,89,11,0,0,19,6,6,6,6,6,6,26,0,0,0,0,0,0,0,0,1]
private theorem v152 : ok p152 415 432 := by decide +kernel
private def p145 : Tree := .three p146 p149 p152
private theorem v145 : ok p145 127 144 := three v146 v149 v152
private def p101 : Tree := .three p102 p103 p145
private theorem v101 : ok p101 31 48 := three v102 v103 v145
private def p153 : Tree := decode [254]
private theorem v153 : ok p153 47 48 := by decide +kernel
private def p42 : Tree := .three p43 p101 p153
private theorem v42 : ok p42 15 16 := three v43 v101 v153
private def p31 : Tree := .two p32 p42
private theorem v31 : ok p31 7 8 := two v32 v42
private def p3 : Tree := .two p4 p31
private theorem v3 : ok p3 3 4 := two v4 v31
private def p154 : Tree := decode [406]
private theorem v154 : ok p154 5 4 := by decide +kernel
private def p2 : Tree := .two p3 p154
private theorem v2 : ok p2 3 2 := two v3 v154
private def p0 : Tree := .two p1 p2
private theorem v0 : ok p0 2 1 := two v1 v2

/-- A cover tree of the integers at least two, every leaf checked with constant 38. -/
theorem certificate : ∃ t : Tree, accepts check2 38 t 2 1 = true := ⟨p0,v0⟩

#print axioms certificate
end CollatzConjecture.TriplingClockTwoChargedTree

namespace CollatzConjecture.TriplingClockTwoChargedRank
open TriplingIntervalChargedExcept TriplingClockThirteenJointTree
open private checked_sound from Collatz.Community.Ledger.TriplingIntervalChargedExcept
open TriplingClockTwoChargedTree (allow2 check2)

/-- A cover tree of the integers at least two whose leaves pass `check2` with constant 38.
`TriplingClockTwoChargedTree.certificate` provides one. -/
def Certified : Prop := ∃ t : Tree, accepts check2 38 t 2 1=true

theorem certified : Certified := TriplingClockTwoChargedTree.certificate

/-- The joint clock-13 rank with the class `n % 72 = 55` charged by the factor 343. -/
def rank2 (W : ℕ → ℕ) (n : ℕ) : ℕ :=
  max (TriplingClockThirteenJointRank.rank W n) (if n%72=55 then 343*n else 0)

theorem rank2_ge (W : ℕ → ℕ) (n : ℕ) : TriplingClockThirteenJointRank.rank W n≤rank2 W n :=
  le_max_left _ _

theorem floor2 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ) : n≤rank2 W n :=
  (TriplingClockThirteenJointRank.floor hw n).trans (rank2_ge W n)

theorem fund2 {W : ℕ → ℕ} {n : ℕ} (h : n%72=55) : 343*n≤rank2 W n := by
  unfold rank2
  rw [if_pos h]
  exact le_max_right _ _

theorem rank2_eq {W : ℕ → ℕ} {n : ℕ} (h : n%72≠55) :
    rank2 W n=TriplingClockThirteenJointRank.rank W n := by
  unfold rank2
  rw [if_neg h]
  exact max_eq_left (Nat.zero_le _)

theorem oneLeaf2 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B a s K : ℕ} {word : List ℕ} (pass : check2 a s K word=true) (j : ℕ)
    (below : TriplingAgreementBelowWith (rank2 W) P B) (price : K*(a+s*j)<rank2 W B) :
    ∃ z, 0<z ∧ z<a+s*j ∧ (P (a+s*j) ↔ P z) := by
  apply checked_sound hp _ pass
  intro x pos adm paid
  obtain ⟨both,fee⟩ := Bool.and_eq_true_iff.mp paid
  obtain ⟨lit,free⟩ := Bool.and_eq_true_iff.mp both
  have fee' : cost x*x.1≤K*a ∧ cost x*x.2≤K*s := of_decide_eq_true fee
  have small : cost x*value x j≤K*(a+s*j) := by
    dsimp [value]
    nlinarith only [fee'.1,Nat.mul_le_mul_right j fee'.2]
  have basePrice := lightS_sound (compatibleExcept_of_compatible [] hw) lit j
  have one : 1≤cost x := by unfold cost; split_ifs <;> decide
  have off : value x j%72≠55 := avoids_sound free j
  have e : rank2 W (value x j)=TriplingClockThirteenJointRank.rank W (value x j) := rank2_eq off
  apply below _ pos adm
  rw [e]
  apply lt_of_le_of_lt _ price
  apply le_trans _ small
  apply max_le
  · exact basePrice.trans (Nat.le_mul_of_pos_left _ one)
  · exact Nat.mul_le_mul_right _ (TriplingClockThirteenJointRank.costCovers x j)

/-- The 38-interval at `rank2 W`. -/
theorem interval2 (cert : Certified) {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B n : ℕ} (below : TriplingAgreementBelowWith (rank2 W) P B)
    (pos : 0<n) (fee : 38*n<rank2 W B) : P n ↔ P 1 := by
  obtain ⟨tree,cert⟩ := cert
  apply initial_segment_of_integer_descent (N:=n) ?_ n pos le_rfl
  intro x hx bound
  obtain ⟨a,s,k,w,eq,pass⟩ := covers_tree tree 2 1 (x-2) cert
  have h : x=a+s*k := by omega
  subst x
  exact oneLeaf2 hp hw pass k below ((Nat.mul_le_mul_left 38 bound).trans_lt fee)

set_option maxHeartbeats 4000000 in
private theorem phaseThree_class {B v : ℕ} (adm : B%9=1) (odd : Odd v) (physical : 27*B=1+4*v) :
    B%72=55 := by
  obtain ⟨j,hj⟩ := odd
  omega

private theorem phaseThree_small {B : ℕ} (h : 0<B) :
    38*B<343*B ∧ 0<9*B-1 ∧ 38*(9*B-1)<343*B :=
  ⟨by omega,by omega,by omega⟩

/-- The whole clock-2 profile (0,3): every admitted parent `B` with `27 B = 1 + 4 v`, `v` odd. -/
theorem clockTwoPhaseThree (cert : Certified) {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B v : ℕ} (adm : B%9=1) (odd : Odd v) (physical : 27*B=1+4*v)
    (below : TriplingAgreementBelowWith (rank2 W) P B) : P B ↔ P (9*B-1) := by
  have cls : B%72=55 := phaseThree_class adm odd physical
  have bpos : 0<B := Nat.pos_of_ne_zero (fun z => by rw [z] at adm; exact absurd adm (by decide))
  obtain ⟨l1,p2,l2⟩ := phaseThree_small bpos
  have low : P B ↔ P 1 := interval2 cert hp hw below bpos (l1.trans_le (fund2 cls))
  have high : P (9*B-1) ↔ P 1 := interval2 cert hp hw below p2 (l2.trans_le (fund2 cls))
  exact low.trans high.symm

/-- The same statement on the cofactor: `B = 55 + 72 k`, `v = 371 + 486 k`, every `k`. -/
theorem clockTwoPhaseThree_cofactor (cert : Certified) {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (below : TriplingAgreementBelowWith (rank2 W) P (55+72*k)) :
    P (55+72*k) ↔ P (9*(55+72*k)-1) :=
  clockTwoPhaseThree cert hp hw (v:=371+486*k) (by omega) ⟨185+243*k,by ring⟩ (by ring) below

#print axioms interval2
#print axioms clockTwoPhaseThree
#print axioms clockTwoPhaseThree_cofactor
end CollatzConjecture.TriplingClockTwoChargedRank

namespace CollatzConjecture.TriplingWholeClockThirteenChargedTwo
open TriplingAffineRoute TriplingTowerForkRoute TriplingClockThirteenJointRank TriplingClockThirteenJointTree
open TriplingClockTwoChargedRank
open private follow finish small from Collatz.Community.Ledger.TriplingTowerForkRoute
open private shallowResidue from Collatz.Community.Ledger.TriplingClockThirteenJointRank

def safePay (A S : ℕ) (x : Form) : Bool :=
  light x && TriplingIntervalChargedExcept.avoids x 72 55 && small A S (cost x) x

def safePlain (a s F den : ℕ) (word : String) : Bool :=
  finish (F*a) (F*s) den (follow (safePay (F*a) (F*s)) (a,s) (digits word))

def safeFork (a s F den : ℕ) (pre left right : String) : Bool :=
  let fee := safePay (F*a) (F*s)
  let doneWord := fun x w => finish (F*a) (F*s) den (follow fee x (digits w))
  match follow fee (a,s) (digits pre) with
  | none => false
  | some x => decide (x.1%2=1 ∧ x.2%2=0) &&
      doneWord ((x.1-1)/2,x.2/2) left && doneWord (2*x.1+1,2*x.2) right

def safe (F den : ℕ) : Cover → ℕ → ℕ → Bool
  | .word w, a, s => safePlain a s F den w
  | .fork p l r, a, s => safeFork a s F den p l r
  | .two l r, a, s => safe F den l a (2*s) && safe F den r (a+s) (2*s)
  | .three l m r, a, s =>
      safe F den l a (3*s) && safe F den m (a+s) (3*s) && safe F den r (a+2*s) (3*s)

open private small_sound finish_sound walk_label test_mod from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem safeFollow_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B Ab Sb k : ℕ}
    (budget : Ab+Sb*k ≤ rank2 W B) (below : TriplingAgreementBelowWith (rank2 W) P B)
    {x y : Form} {w : List ℕ} (h : follow (safePay Ab Sb) x w=some y) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp _ w x y h
  intro c hc hm paid
  obtain ⟨both,sz⟩ := Bool.and_eq_true_iff.mp paid
  obtain ⟨lc,free⟩ := Bool.and_eq_true_iff.mp both
  have strict : cost c*value c k < Ab+Sb*k := small_sound sz k
  have one : 1≤cost c := by unfold cost; split_ifs <;> decide
  have off : value c k%72≠55 := TriplingIntervalChargedExcept.avoids_sound free k
  have e : rank2 W (value c k)=rank W (value c k) := rank2_eq off
  apply below _ hc hm
  rw [e]
  apply lt_of_le_of_lt _ (strict.trans_le budget)
  apply max_le
  · exact (light_sound hw lc k).trans (Nat.le_mul_of_pos_left _ one)
  · exact Nat.mul_le_mul_right _ (costCovers c k)

private theorem safePlain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B a s F den k : ℕ} {w : String}
    (h : safePlain a s F den w=true) (budget : F*(a+s*k) ≤ rank2 W B)
    (below : TriplingAgreementBelowWith (rank2 W) P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  obtain ⟨x,hx,pos,fee⟩ := finish_sound h k
  exact ⟨value x k,pos,fee,safeFollow_label hp hw budget below hx⟩

private theorem safeFork_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B a s F den k : ℕ}
    {pre wa wb : String}
    (h : safeFork a s F den pre wa wb=true) (budget : F*(a+s*k) ≤ rank2 W B)
    (below : TriplingAgreementBelowWith (rank2 W) P B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  rw [show F*(a+s*k)=F*a+F*s*k by ring] at budget ⊢
  unfold safeFork at h
  cases hx : follow (safePay (F*a) (F*s)) (a,s) (digits pre) with
  | none => simp [hx] at h
  | some x =>
    simp only [hx,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨odd,even⟩,fa⟩,fb⟩ := h
    have first : P (a+s*k) ↔ P (value x k) := safeFollow_label hp hw budget below hx
    have vodd : value x k%2=1 := test_mod x.1 x.2 k 2 1 odd even
    obtain ⟨ya,hya,posa,feea⟩ := finish_sound fa k
    obtain ⟨yb,hyb,posb,feeb⟩ := finish_sound fb k
    have la := safeFollow_label hp hw budget below hya
    have lb := safeFollow_label hp hw budget below hyb
    have va : value ((x.1-1)/2,x.2/2) k=(value x k-1)/2 := by
      change (x.1-1)/2+x.2/2*k=(x.1+x.2*k-1)/2
      have hs : x.2*k=2*(x.2/2*k) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
      rw [hs]; omega
    have vb : value (2*x.1+1,2*x.2) k=2*value x k+1 := by
      change 2*x.1+1+2*x.2*k=2*(x.1+x.2*k)+1
      ring
    rw [va] at la
    rw [vb] at lb
    rcases tower_fork hp vodd with t|t
    · exact ⟨value ya k,posa,feea,first.trans (t.trans la)⟩
    · exact ⟨value yb k,posb,feeb,first.trans (t.trans lb)⟩

theorem safeCover_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B F den : ℕ}
    (below : TriplingAgreementBelowWith (rank2 W) P B)
    (t : Cover) (a s k : ℕ) (h : safe F den t a s=true) (budget : F*(a+s*k) ≤ rank2 W B) :
    ∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y) := by
  induction t generalizing a s k with
  | word w =>
    simp only [safe] at h
    exact safePlain_sound hp hw h budget below
  | fork p wa wb =>
    simp only [safe] at h
    exact safeFork_sound hp hw h budget below
  | two l r hl hr =>
    simp only [safe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=2*j ∨ k=2*j+1 := ⟨k/2,by omega⟩
    rcases e with e|e
    · have eq : a+s*k=a+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1 budget
    · have eq : a+s*k=a+s+(2*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget
  | three l m r hl hm hr =>
    simp only [safe,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget


private structure Arm where
  site : EarlySignedAffine
  times : ℕ × ℕ
  fee : ℕ
  cover : Cover

private structure Row where
  d : ℕ
  D : ℕ
  seed : ℕ
  low : Arm
  up : Arm

private def row (i : Fin 40) : Row := match i.val with
  | 0 => ⟨1,3,113171,⟨⟨113171,147456⟩,(1,0),2,.two (.two (.word "OOHHOOHOHOHOHGOHHIDIDDIDDDDIIIIRHHHH") (.two (.fork "OOHHOOHOHOHOHHOH" "" "ODDIDDDIIRHHOHOOHH") (.word "OOHHOOHOHOHOHHOHH"))) (.two (.two (.fork "OOHHOOHOHOHOHHH" "" "ODGOHHIDIIDDDIIRHHOHOOOHODDIIR") (.word "OOHHOOHOHOHOHHHOH")) (.word "OOHHOOHOHOHOHHHH"))⟩,⟨⟨373,486⟩,(14,0),39,.word ""⟩⟩
  | 1 => ⟨1,4,125105,⟨⟨5567,6561⟩,(15,0),39,.word ""⟩,⟨⟨4948,5832⟩,(12,0),39,.word ""⟩⟩
  | 2 => ⟨2,4,59569,⟨⟨59569,147456⟩,(2,0),4,.word "OHOHHHOHOOHOH"⟩,⟨⟨59568,147456⟩,(16,14),4,.word "HHHH"⟩⟩
  | 3 => ⟨2,5,63547,⟨⟨5655,13122⟩,(16,1),39,.word ""⟩,⟨⟨3770,8748⟩,(14,0),39,.word ""⟩⟩
  | 4 => ⟨3,5,30779,⟨⟨4109,19683⟩,(17,0),39,.word ""⟩,⟨⟨3652,17496⟩,(14,0),39,.word ""⟩⟩
  | 5 => ⟨3,6,130409,⟨⟨17408,19683⟩,(17,0),39,.word ""⟩,⟨⟨23210,26244⟩,(15,0),39,.word ""⟩⟩
  | 6 => ⟨4,6,114025,⟨⟨27059,34992⟩,(14,0),39,.word ""⟩,⟨⟨10147,13122⟩,(17,0),39,.word ""⟩⟩
  | 7 => ⟨4,7,147235,⟨⟨147235,147456⟩,(4,0),16,.word "OOHHH"⟩,⟨⟨1177879,1179648⟩,(18,17),2,.word "OOOHHHHOR"⟩⟩
  | 8 => ⟨5,7,65315,⟨⟨65315,147456⟩,(5,0),32,.word "I"⟩,⟨⟨522519,1179648⟩,(19,17),4,.word "OOOHHHHOOHOHH"⟩⟩
  | 9 => ⟨5,8,76385,⟨⟨76385,147456⟩,(5,0),32,.word "I"⟩,⟨⟨1222159,2359296⟩,(19,18),2,.word "OOOOHHHHORH"⟩⟩
  | 10 => ⟨6,8,109153,⟨⟨109153,147456⟩,(6,0),64,.word ""⟩,⟨⟨1746447,2359296⟩,(20,18),4,.word "OOOOHHHHOOHOHHI"⟩⟩
  | 11 => ⟨6,9,112843,⟨⟨112843,147456⟩,(6,0),39,.word ""⟩,⟨⟨169263,221184⟩,(18,11),39,.word ""⟩⟩
  | 12 => ⟨7,9,129227,⟨⟨129227,147456⟩,(7,0),128,.word ""⟩,⟨⟨4135263,4718592⟩,(21,19),4,.word "OOOOOHHHHOR"⟩⟩
  | 13 => ⟨7,10,32153,⟨⟨32153,147456⟩,(7,0),64,.word ""⟩,⟨⟨1028895,4718592⟩,(21,19),4,.word "OOOOOHOHHORHI"⟩⟩
  | 14 => ⟨8,10,114073,⟨⟨456292,589824⟩,(6,0),39,.word ""⟩,⟨⟨730891,944784⟩,(20,2),39,.word ""⟩⟩
  | 15 => ⟨8,11,130867,⟨⟨130867,147456⟩,(8,0),64,.word ""⟩,⟨⟨8375487,9437184⟩,(22,20),4,.word "OOOOOOHOHHORHOHOH"⟩⟩
  | 16 => ⟨9,11,98099,⟨⟨98099,147456⟩,(9,0),64,.word ""⟩,⟨⟨6278335,9437184⟩,(23,20),8,.word "OOOOOOHOHHORH"⟩⟩
  | 17 => ⟨9,12,103697,⟨⟨103697,147456⟩,(9,0),64,.word ""⟩,⟨⟨13273215,18874368⟩,(23,21),4,.word "OOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 18 => ⟨10,12,87313,⟨⟨87313,147456⟩,(10,0),64,.word ""⟩,⟨⟨11176063,18874368⟩,(24,21),8,.word "OOOOOOOHOHHORHI"⟩⟩
  | 19 => ⟨10,13,40027,⟨⟨40027,147456⟩,(10,0),64,.word ""⟩,⟨⟨10246911,37748736⟩,(24,22),4,.word "OOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 20 => ⟨11,13,105563,⟨⟨105563,147456⟩,(11,0),64,.word ""⟩,⟨⟨27024127,37748736⟩,(25,22),8,.word "OOOOOOOOHOHHORHOHOHODDIDDIDIDIIRH"⟩⟩
  | 21 => ⟨11,14,138953,⟨⟨138953,147456⟩,(11,0),64,.word ""⟩,⟨⟨71143935,75497472⟩,(25,23),4,.word "OOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩⟩
  | 22 => ⟨12,14,24265,⟨⟨24265,147456⟩,(12,0),64,.word ""⟩,⟨⟨12423679,75497472⟩,(26,23),8,.word "OOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 23 => ⟨12,15,84547,⟨⟨84547,147456⟩,(12,0),64,.word ""⟩,⟨⟨86576127,150994944⟩,(26,24),4,.word "OOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩⟩
  | 24 => ⟨13,15,100931,⟨⟨100931,147456⟩,(13,0),64,.word ""⟩,⟨⟨103353343,150994944⟩,(27,24),8,.word "OOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHH"⟩⟩
  | 25 => ⟨13,16,22721,⟨⟨22721,147456⟩,(13,0),64,.word ""⟩,⟨⟨46532607,301989888⟩,(27,25),4,.word "ODGOHHOHOOHOOHHOOOOHHIDIIRHH"⟩⟩
  | 26 => ⟨14,16,104641,⟨⟨104641,147456⟩,(14,0),64,.word ""⟩,⟨⟨214304767,301989888⟩,(28,25),8,.word "OOOOOOOOOOOHOHHORHOHOHODDIDDIDIDIIRHHOOHH"⟩⟩
  | 27 => ⟨14,17,29419,⟨⟨29419,147456⟩,(14,0),64,.word ""⟩,⟨⟨120500223,603979776⟩,(28,26),4,.word "ODGOHHOHOOHOOHOHHORHHOOHH"⟩⟩
  | 28 => ⟨15,17,144107,⟨⟨144107,147456⟩,(15,0),64,.word ""⟩,⟨⟨1180524543,1207959552⟩,(29,27),4,.word "ODGOHHOHOOHOOHOOOOOOOHHHHORDIDIDIIRHH"⟩⟩
  | 29 => ⟨15,18,119033,⟨⟨119033,147456⟩,(15,0),64,.word ""⟩,⟨⟨975118335,1207959552⟩,(29,27),4,.word "OOOOOOOOOOOOOHOHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHI"⟩⟩
  | 30 => ⟨16,18,102649,⟨⟨102649,147456⟩,(16,0),64,.word ""⟩,⟨⟨1681801215,2415919104⟩,(30,28),4,.word "ODGOHHOHOOHOOHOOHHOOOOHHIDIIRHHOOHH"⟩⟩
  | 31 => ⟨16,19,45139,⟨⟨45139,147456⟩,(16,0),64,.word ""⟩,⟨⟨739557375,2415919104⟩,(30,28),4,.word "ODGOHHOHOOHOOHOOHHHOOOHHHHHHI"⟩⟩
  | 32 => ⟨17,19,110675,⟨⟨110675,147456⟩,(17,0),64,.word ""⟩,⟨⟨3626598399,4831838208⟩,(31,29),4,.word "ODGOHHOHOOHOOHOOHOHHORHHOOHH"⟩⟩
  | 33 => ⟨17,20,91505,⟨⟨91505,147456⟩,(17,0),64,.word ""⟩,⟨⟨2998435839,4831838208⟩,(31,29),4,.word "ODGOHHOHOOHOOHOOHOHOHHOHOHHHHII"⟩⟩
  | 34 => ⟨18,20,124273,⟨⟨124273,147456⟩,(18,0),64,.word ""⟩,⟨⟨8144355327,9663676416⟩,(32,30),4,.word "OOOOOOOOOOOOOOOOHHHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHI"⟩⟩
  | 35 => ⟨18,21,117883,⟨⟨117883,147456⟩,(18,0),64,.word ""⟩,⟨⟨7725580287,9663676416⟩,(32,30),4,.word "OOOOOOOOOOOOOOOOHOHHOOHOHHOOHHIDIIDIDIDIIRHHOOHHIDDDIDROOHHOHH"⟩⟩
  | 36 => ⟨19,21,134267,⟨⟨134267,147456⟩,(19,0),64,.word ""⟩,⟨⟨17598644223,19327352832⟩,(33,31),4,.word "ODGOHHOHOOHOOHOOHOOHHHOOOHHHHHHII"⟩⟩
  | 37 => ⟨19,22,82985,⟨⟨82985,147456⟩,(19,0),64,.word ""⟩,⟨⟨10877009919,19327352832⟩,(33,31),4,.word "ODGOHHOHOOHOOHOOHOOHHOOHHIDROOHHOHHH"⟩⟩
  | 38 => ⟨20,22,17449,⟨⟨17449,147456⟩,(20,0),64,.word ""⟩,⟨⟨4574150655,38654705664⟩,(34,32),4,.word "ODGOHHOHOOHOOHOOHOOHOHOHHOHOHHHHIDDIDDDDDDDIIRHHOHOHHH"⟩⟩
  | _ => ⟨20,23,49507,⟨⟨49507,147456⟩,(20,0),64,.word ""⟩,⟨⟨12977963007,38654705664⟩,(34,32),4,.word "ODGOHHOHOOHOOHOOHOOHOHHOROOHHOHHH"⟩⟩

private def start (r : Row) : EarlySignedAffine := ⟨2^r.d*r.seed,2^r.d*147456⟩
private def finishArm (r : Row) : EarlySignedAffine := ⟨9*(start r).seed-1,9*(start r).stride⟩
private def armGood (b x : EarlySignedAffine) (a : Arm) : Prop :=
  earlySignedCheck b a.site 0 a.times x []=true ∧
  a.fee*a.site.seed≤b.seed ∧ a.fee*a.site.stride≤b.stride ∧
  safe a.fee 38 a.cover a.site.seed a.site.stride=true

private instance (b x : EarlySignedAffine) (a : Arm) : Decidable (armGood b x a) := by
  unfold armGood; infer_instance

private def good (i : Fin 40) : Prop :=
  let r := row i
  r.d=i.val/2+1 ∧ r.D=r.d+2+i.val%2 ∧
  0<r.seed ∧ r.seed<147456 ∧ (3^r.D*r.seed)%16384=8193 ∧
  Nat.gcd 16384 (3^r.D)=1 ∧ (2^r.d*r.seed)%9=1 ∧ Nat.gcd 9 (2^r.d)=1 ∧
  armGood (start r) (start r) r.low ∧ armGood (start r) (finishArm r) r.up
private instance (i : Fin 40) : Decidable (good i) := by unfold good; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4800000 in
private theorem allGood : ∀ i : Fin 40, good i := by decide +kernel

open private EarlySignedAffine.join_label from Collatz.Ledger.TriplingEarlySignedCutoff

private theorem labelArm (cert : Certified) {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b x : EarlySignedAffine} {a : Arm} (goodArm : armGood b x a) (k : ℕ) {B : ℕ}
    (atB : b.value k=B) (below : TriplingAgreementBelowWith (rank2 W) P B) :
    P (x.value k) ↔ P 1 := by
  obtain ⟨joint,seedFee,strideFee,paid⟩ := goodArm
  have cap : a.fee*(a.site.seed+a.site.stride*k)≤b.value k := by
    unfold EarlySignedAffine.value
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_le_add seedFee (Nat.mul_le_mul_right _ strideFee)
  have budget := cap.trans (atB.le.trans (floor2 hw B))
  obtain ⟨y,pos,small,label⟩ := safeCover_sound hp hw below _ _ _ k paid budget
  have joined : P (x.value k) ↔ P (a.site.value k) :=
    EarlySignedAffine.join_label hp (i:=a.times.1) (j:=a.times.2) (of_decide_eq_true joint) k
  exact joined.trans (label.trans (interval2 cert hp hw below pos (small.trans_le budget)))

theorem shallowDepths (cert : Certified) {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (lo : 1≤d) (hi : d≤20) (phase : D=d+2 ∨ D=d+3)
    (adm : (2^d*u)%9=1) (odd : Odd v) (physical : 3^D*u=1+2^13*v)
    (below : TriplingAgreementBelowWith (rank2 W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let i : Fin 40 := ⟨2*(d-1)+(D-(d+2)),by omega⟩
  obtain ⟨dep,ph,positive,small,r₂,g₂,r₉,g₉,left,right⟩ := allGood i
  have hid : (row i).d=d := by change (row i).d=(2*(d-1)+(D-(d+2)))/2+1 at dep; omega
  have hiD : (row i).D=D := by change (row i).D=(row i).d+2+(2*(d-1)+(D-(d+2)))%2 at ph; omega
  rw [hiD] at r₂ g₂
  rw [hid] at r₉ g₉
  have h₂ : 3^D*u ≡ 3^D*(row i).seed [MOD 16384] := by
    change (3^D*u)%16384=(3^D*(row i).seed)%16384
    rw [physical,r₂]
    obtain ⟨v',hv'⟩ := odd
    change (1+8192*v)%16384=8193
    omega
  have hu₂ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) h₂
  rw [g₂,Nat.div_one] at hu₂
  have h₉ : 2^d*u ≡ 2^d*(row i).seed [MOD 9] := adm.trans r₉.symm
  have hu₉ := Nat.ModEq.cancel_left_div_gcd (by decide : 0<9) h₉
  rw [g₉,Nat.div_one] at hu₉
  have crt := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 9 16384)).mp ⟨hu₉,hu₂⟩
  change u%147456=(row i).seed%147456 at crt
  rw [Nat.mod_eq_of_lt small] at crt
  have raw : (row i).seed+147456*(u/147456)=u := by rw [←crt, Nat.mod_add_div]
  have atB : (start (row i)).value (u/147456)=2^d*u := by
    simp only [start, EarlySignedAffine.value,hid,Nat.mul_assoc,←Nat.mul_add,raw]
  have positiveB : 0<(start (row i)).seed := Nat.mul_pos (Nat.pow_pos (by decide)) positive
  have atH : (finishArm (row i)).value (u/147456)=9*(2^d*u)-1 := by
    rw [←atB]; simp only [finishArm,EarlySignedAffine.value,Nat.mul_add,Nat.mul_assoc]; omega
  have l := labelArm cert hp hw left (u/147456) atB below
  have r := labelArm cert hp hw right (u/147456) atB below
  rw [atB] at l
  rw [atH] at r
  exact l.trans r.symm

namespace Two
open TriplingClockThirteenDepthZeroPhaseTwo (Chain)
open private heavy cofactor posOf smallOf bigOf from Collatz.Community.Ledger.TriplingClockThirteenDepthZeroPhaseTwo
def ok (F den : ℕ) : Chain → ℕ → ℕ → Bool
  | .leaf c, a, s => safe F den c a s
  | .charged, a, s => decide (a%4782969=1 ∧ s%4782969=0)
  | .three l m r, a, s => ok F den l a (3*s) && ok F den m (a+s) (3*s) && ok F den r (a+2*s) (3*s)

private theorem form_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) : (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

/-- Each point of an accepted chain tree either descends under the budget or is
in the charged class. -/
theorem chain_sound {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {B F den : ℕ}
    (below : TriplingAgreementBelowWith (rank2 W) P B)
    (t : Chain) (a s k : ℕ) (h : ok F den t a s=true) (budget : F*(a+s*k) ≤ rank2 W B) :
    (∃ y, 0<y ∧ den*y<F*(a+s*k) ∧ (P (a+s*k) ↔ P y)) ∨ (a+s*k)%4782969=1 := by
  induction t generalizing a s k with
  | leaf c =>
    simp only [ok] at h
    exact Or.inl (safeCover_sound hp hw below c a s k h budget)
  | charged =>
    simp only [ok, decide_eq_true_eq] at h
    exact Or.inr (form_mod a s k _ _ h.1 h.2)
  | three l m r hl hm hr =>
    simp only [ok,Bool.and_eq_true] at h
    obtain ⟨j,e⟩ : ∃ j, k=3*j ∨ k=3*j+1 ∨ k=3*j+2 := ⟨k/3,by omega⟩
    rcases e with e|e|e
    · have eq : a+s*k=a+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hl _ _ _ h.1.1 budget
    · have eq : a+s*k=a+s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hm _ _ _ h.1.2 budget
    · have eq : a+s*k=a+2*s+(3*s)*j := by rw [e]; ring
      rw [eq] at budget ⊢
      exact hr _ _ _ h.2 budget


private def tree : Chain :=
  (.three
    (.three
      (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH"))
      (.three
        (.leaf (.word "OHOOHODDIRHODDDDIDIRHOHOHHHH"))
        (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH"))
        (.leaf (.word "OHOOHODDIRHOOHODDIIIIDDDIIGHOHHOHOOHHHOHOHODDIDDIDIIIRHHH")))
      (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH")))
    (.three
      (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH"))
      (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
      (.three
        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
        (.three
          (.three
            (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
            (.three
              (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
              (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
              (.three
                (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                (.three
                  (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                  (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                  (.three
                    (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                    (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                    (.three
                      (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                      (.three
                        (.three
                          (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH"))
                          .charged
                          (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH")))
                        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
                        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))
                      (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))))
                (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))))
            (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))
          (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))
          (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH")))
        (.leaf (.word "OHOOHODDIRHOOHOHOHODDIDDIDRDIDROOHOOOHHHOHH"))))
    (.leaf (.fork "OHOOHOHOHOHOHHI" "DIIII" "ODDIDDIDIIIRHHH")))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem passes : ok 1 38 tree 60985 147456=true := by decide +kernel

theorem compare (cert : Certified) {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {u v : ℕ} (adm : u%9=1) (hv : Odd v) (physical : 9*u=1+8192*v)
    (below : TriplingAgreementBelowWith (rank2 W) P u) : P u ↔ P (9*u-1) := by
  have upper : P (9*u-1) ↔ P v := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (u:=u) (v:=v) (by omega)
      (by decide : 2≤13) (by decide : 2=0+2 ∨ 2=0+3) (by norm_num; omega))
  obtain ⟨k,rfl⟩ : ∃ k, u=60985+147456*k := ⟨u/147456,(cofactor adm hv physical).symm⟩
  have fund := floor2 hw (60985+147456*k)
  have vPay := interval2 cert hp hw below hv.pos ((smallOf physical).trans_le fund)
  have budget := (one_mul (60985+147456*k)).le.trans fund
  rcases chain_sound hp hw below tree 60985 147456 k passes budget with ⟨z,zPos,zFee,zLab⟩ | charged
  · exact (zLab.trans (interval2 cert hp hw below zPos (zFee.trans_le budget))).trans (upper.trans vPay).symm
  · have big := bigOf (posOf adm) (((heavy charged).trans (hw.1 _)).trans ((dominates W _).trans (rank2_ge W _)))
    exact (interval2 cert hp hw below (posOf adm) big).trans (upper.trans vPay).symm
end Two

/-- At every depth and in either phase, every admitted clock-13 parent has the tripling
comparison under the rank `rank2 W`, which also charges the clock-2 class 55 mod 72. -/
theorem agreement (cert : Certified) {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (odd : Odd v)
    (physical : 3^D*u=1+2^13*v) (below : TriplingAgreementBelowWith (rank2 W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases big : 21≤d
  · have hu : 0<u := by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at adm
    have div := (pow_dvd_pow 2 big).trans (dvd_mul_right (2^d) u)
    have fund := (highFund (W:=W)
      (show (2^d*u)%2097152=0 from Nat.mod_eq_zero_of_dvd div)).trans (rank2_ge W _)
    apply TriplingClockThirteenParentBudget.agreement_of_interval hp
      (fun _ pos fee => interval2 cert hp hw below pos fee) (by omega) hu odd physical
    rcases phase with p|p
    · exact Or.inl ⟨p, (show 5*(2^d*u)≤10*(2^d*u) by omega).trans fund⟩
    · exact Or.inr ⟨p,fund⟩
  by_cases positive : 1≤d
  · exact shallowDepths cert hp hw positive (by omega) phase adm odd physical below
  have zero : d=0 := by omega
  subst d
  simp only [pow_zero,one_mul] at adm below ⊢
  rcases phase with rfl|rfl
  · exact Two.compare cert hp hw adm odd (by simpa using physical) below
  · have phys : 27*u=1+8192*v := by simpa using physical
    exact shallowAtRank (V:=rank2 W) hp adm odd phys
      ((shallowFund (shallowResidue adm odd phys)).trans (rank2_ge W u))
      (fun _ pos fee => interval2 cert hp hw below pos fee)

#print axioms agreement
end CollatzConjecture.TriplingWholeClockThirteenChargedTwo

namespace CollatzConjecture.TriplingClockTwoChargedWhole
open TriplingClockTwoChargedRank

/-- A parent whose rank is at least `343 B` needs no word: `B` and `9 B - 1` are both in the
38-interval. -/
theorem charged_parent {P : ℕ → Prop} {R B : ℕ} (hB : 0<B) (fund : 343*B≤R)
    (interval : ∀ n, 0<n → 38*n<R → (P n ↔ P 1)) : P B ↔ P (9*B-1) :=
  (interval B hB (by omega)).trans (interval (9*B-1) (by omega) (by omega)).symm

/-- The 38-interval at `rank2 W`. -/
theorem interval {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B n : ℕ} (below : TriplingAgreementBelowWith (rank2 W) P B)
    (pos : 0<n) (fee : 38*n<rank2 W B) : P n ↔ P 1 :=
  interval2 certified hp hw below pos fee

/-- Clock 2, profile (0,3): every admitted parent `B` with `27 B = 1 + 4 v`, `v` odd. -/
theorem clockTwoPhaseThree {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B v : ℕ} (adm : B%9=1) (odd : Odd v) (physical : 27*B=1+4*v)
    (below : TriplingAgreementBelowWith (rank2 W) P B) : P B ↔ P (9*B-1) :=
  TriplingClockTwoChargedRank.clockTwoPhaseThree certified hp hw adm odd physical below

/-- The same on the cofactor: `B = 55 + 72 k`, every `k`. -/
theorem clockTwoPhaseThree_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (below : TriplingAgreementBelowWith (rank2 W) P (55+72*k)) :
    P (55+72*k) ↔ P (9*(55+72*k)-1) :=
  TriplingClockTwoChargedRank.clockTwoPhaseThree_cofactor certified hp hw k below

/-- Every clock-13 profile at the same rank. -/
theorem clockThirteen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (phase : D=d+2 ∨ D=d+3) (adm : (2^d*u)%9=1) (odd : Odd v)
    (physical : 3^D*u=1+2^13*v) (below : TriplingAgreementBelowWith (rank2 W) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) :=
  TriplingWholeClockThirteenChargedTwo.agreement certified hp hw phase adm odd physical below

#print axioms charged_parent
#print axioms interval
#print axioms clockTwoPhaseThree
#print axioms clockTwoPhaseThree_cofactor
#print axioms clockThirteen
end CollatzConjecture.TriplingClockTwoChargedWhole
