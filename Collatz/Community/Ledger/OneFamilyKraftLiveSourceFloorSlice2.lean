import Collatz.Community.Ledger.OneFamilyKraftLiveSourceFloorCore

/-! # Kraft live-source coverage, chunks 100..149 (part lean-c60f6270955c)

Each decoded chunk `i` of `TriplingMersenneSupport.chunks` is certified by
`OneFamilyKraftLiveSourceFloorSplit.chunk_of_checks` with its own literal drop certificates
(ray, residue mod the 2^27 period, clock). These are kernel computations. -/

namespace CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
open OneFamilyKraftLiveSourceFloorSplit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem chunk_100 : ChunkSafe 100 :=
  chunk_of_checks 100 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_101 : ChunkSafe 101 :=
  chunk_of_checks 101 [⟨⟨581151,497664,9929530,8503056⟩,190250,24⟩,
    ⟨⟨747039,497664,12763882,8503056⟩,5782655,24⟩,
    ⟨⟨912927,497664,15598234,8503056⟩,2986452,24⟩,
    ⟨⟨636447,497664,10874314,8503056⟩,2054385,24⟩,
    ⟨⟨802335,497664,13708666,8503056⟩,7646790,24⟩,
    ⟨⟨968223,497664,16543018,8503056⟩,4850587,24⟩,
    ⟨⟨525855,497664,8984746,8503056⟩,6714723,24⟩,
    ⟨⟨691743,497664,11819098,8503056⟩,3918520,24⟩,
    ⟨⟨857631,497664,14653450,8503056⟩,1122317,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_102 : ChunkSafe 102 :=
  chunk_of_checks 102 [⟨⟨544287,497664,9299674,8503056⟩,1743696,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_103 : ChunkSafe 103 :=
  chunk_of_checks 103 [⟨⟨710175,497664,12134026,8503056⟩,7336101,24⟩,
    ⟨⟨876063,497664,14968378,8503056⟩,4539898,24⟩,
    ⟨⟨599583,497664,10244458,8503056⟩,3607831,24⟩,
    ⟨⟨765471,497664,13078810,8503056⟩,811628,24⟩,
    ⟨⟨931359,497664,15913162,8503056⟩,6404033,24⟩,
    ⟨⟨654879,497664,11189242,8503056⟩,5471966,24⟩,
    ⟨⟨820767,497664,14023594,8503056⟩,2675763,24⟩,
    ⟨⟨507423,497664,8669818,8503056⟩,3297142,24⟩,
    ⟨⟨673311,497664,11504170,8503056⟩,500939,24⟩,
    ⟨⟨839199,497664,14338522,8503056⟩,6093344,24⟩,
    ⟨⟨604191,497664,13764250,11337408⟩,166447,24⟩,
    ⟨⟨728607,497664,12448954,8503056⟩,2365074,24⟩,
    ⟨⟨894495,497664,15283306,8503056⟩,7957479,24⟩,
    ⟨⟨618015,497664,10559386,8503056⟩,7025412,24⟩,
    ⟨⟨783903,497664,13393738,8503056⟩,4229209,24⟩,
    ⟨⟨949791,497664,16228090,8503056⟩,1433006,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_104 : ChunkSafe 104 :=
  chunk_of_checks 104 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_105 : ChunkSafe 105 :=
  chunk_of_checks 105 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_106 : ChunkSafe 106 :=
  chunk_of_checks 106 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_107 : ChunkSafe 107 :=
  chunk_of_checks 107 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_108 : ChunkSafe 108 :=
  chunk_of_checks 108 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_109 : ChunkSafe 109 :=
  chunk_of_checks 109 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_110 : ChunkSafe 110 :=
  chunk_of_checks 110 [⟨⟨517663,497664,8844778,8503056⟩,3331663,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_111 : ChunkSafe 111 :=
  chunk_of_checks 111 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_112 : ChunkSafe 112 :=
  chunk_of_checks 112 [⟨⟨800287,497664,13673674,8503056⟩,2606721,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_113 : ChunkSafe 113 :=
  chunk_of_checks 113 [⟨⟨744991,497664,12728890,8503056⟩,742586,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_114 : ChunkSafe 114 :=
  chunk_of_checks 114 [⟨⟨522367,497664,8925130,8503056⟩,1856209,13⟩,
    ⟨⟨992383,497664,50867434,25509168⟩,1209333,32⟩,
    ⟨⟨568447,497664,29137402,25509168⟩,6491050,32⟩,
    ⟨⟨734335,497664,37640458,25509168⟩,3694847,32⟩,
    ⟨⟨900223,497664,46143514,25509168⟩,898644,32⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_115 : ChunkSafe 115 :=
  chunk_of_checks 115 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_116 : ChunkSafe 116 :=
  chunk_of_checks 116 [⟨⟨965311,497664,7330330,3779136⟩,1604335,21⟩,
    ⟨⟨854719,497664,131433130,76527504⟩,2316651,18⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_117 : ChunkSafe 117 :=
  chunk_of_checks 117 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_118 : ChunkSafe 118 :=
  chunk_of_checks 118 [⟨⟨791791,497664,81170938,51018336⟩,4107413,26⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_119 : ChunkSafe 119 :=
  chunk_of_checks 119 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_120 : ChunkSafe 120 :=
  chunk_of_checks 120 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_121 : ChunkSafe 121 :=
  chunk_of_checks 121 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_122 : ChunkSafe 122 :=
  chunk_of_checks 122 [⟨⟨960559,497664,14588506,7558272⟩,642347,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_123 : ChunkSafe 123 :=
  chunk_of_checks 123 [⟨⟨806959,497664,12255706,7558272⟩,124532,21⟩,
    ⟨⟨972847,497664,14775130,7558272⟩,474057,21⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_124 : ChunkSafe 124 :=
  chunk_of_checks 124 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_125 : ChunkSafe 125 :=
  chunk_of_checks 125 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_126 : ChunkSafe 126 :=
  chunk_of_checks 126 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_127 : ChunkSafe 127 :=
  chunk_of_checks 127 [⟨⟨867483,497664,14821786,8503056⟩,7141476,24⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_128 : ChunkSafe 128 :=
  chunk_of_checks 128 [⟨⟨709659,497664,982141210,688747536⟩,4825388,26⟩,
    ⟨⟨875547,497664,1211723722,688747536⟩,2029185,26⟩,
    ⟨⟨764955,497664,1058668714,688747536⟩,6689523,26⟩,
    ⟨⟨930843,497664,1288251226,688747536⟩,3893320,26⟩,
    ⟨⟨654363,497664,905613706,688747536⟩,2961253,26⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_129 : ChunkSafe 129 :=
  chunk_of_checks 129 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_130 : ChunkSafe 130 :=
  chunk_of_checks 130 [⟨⟨871515,497664,1470682,839808⟩,336886,13⟩,
    ⟨⟨760923,497664,1284058,839808⟩,802920,13⟩,
    ⟨⟨502875,497664,848602,839808⟩,142706,13⟩,
    ⟨⟨668763,497664,1128538,839808⟩,492231,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_131 : ChunkSafe 131 :=
  chunk_of_checks 131 [⟨⟨613467,497664,1035226,839808⟩,725248,13⟩,
    ⟨⟨779355,497664,1315162,839808⟩,26197,13⟩,
    ⟨⟨945243,497664,1595098,839808⟩,375722,13⟩,
    ⟨⟨742491,497664,1252954,839808⟩,531067,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_132 : ChunkSafe 132 :=
  chunk_of_checks 132 [⟨⟨930555,497664,1766602,944784⟩,8281481,16⟩,
    ⟨⟨561915,497664,1066762,944784⟩,7038725,16⟩,
    ⟨⟨727803,497664,1381690,944784⟩,4242522,16⟩,
    ⟨⟨893691,497664,1696618,944784⟩,1446319,16⟩,
    ⟨⟨783099,497664,1486666,944784⟩,6106657,16⟩,
    ⟨⟨635643,497664,1206730,944784⟩,3931833,16⟩,
    ⟨⟨967419,497664,1836586,944784⟩,6728035,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_133 : ChunkSafe 133 :=
  chunk_of_checks 133 [⟨⟨525051,497664,996778,944784⟩,203563,16⟩,
    ⟨⟨580347,497664,1101754,944784⟩,2067698,16⟩,
    ⟨⟨746235,497664,1416682,944784⟩,7660103,16⟩,
    ⟨⟨844539,497664,1603306,944784⟩,6313783,16⟩,
    ⟨⟨918267,497664,1743274,944784⟩,3206891,16⟩,
    ⟨⟨641787,497664,1218394,944784⟩,2274824,16⟩,
    ⟨⟨807675,497664,1533322,944784⟩,7867229,16⟩,
    ⟨⟨973563,497664,1848250,944784⟩,5071026,16⟩,
    ⟨⟨531195,497664,1008442,944784⟩,6935162,16⟩,
    ⟨⟨862971,497664,1638298,944784⟩,1342756,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_134 : ChunkSafe 134 :=
  chunk_of_checks 134 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_135 : ChunkSafe 135 :=
  chunk_of_checks 135 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_136 : ChunkSafe 136 :=
  chunk_of_checks 136 [⟨⟨533595,497664,900442,839808⟩,246269,13⟩,
    ⟨⟨699483,497664,1180378,839808⟩,595794,13⟩,
    ⟨⟨865371,497664,1460314,839808⟩,945319,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_137 : ChunkSafe 137 :=
  chunk_of_checks 137 [⟨⟨552027,497664,931546,839808⟩,518122,13⟩,
    ⟨⟨717915,497664,1211482,839808⟩,867647,13⟩,
    ⟨⟨883803,497664,1491418,839808⟩,168596,13⟩,
    ⟨⟨607323,497664,1024858,839808⟩,285105,13⟩,
    ⟨⟨773211,497664,1304794,839808⟩,634630,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_138 : ChunkSafe 138 :=
  chunk_of_checks 138 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_139 : ChunkSafe 139 :=
  chunk_of_checks 139 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_140 : ChunkSafe 140 :=
  chunk_of_checks 140 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_141 : ChunkSafe 141 :=
  chunk_of_checks 141 [⟨⟨629499,497664,1195066,944784⟩,5588842,16⟩,
    ⟨⟨795387,497664,1509994,944784⟩,2792639,16⟩,
    ⟨⟨961275,497664,1824922,944784⟩,8385044,16⟩,
    ⟨⟨684795,497664,1300042,944784⟩,7452977,16⟩,
    ⟨⟨850683,497664,1614970,944784⟩,4656774,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_142 : ChunkSafe 142 :=
  chunk_of_checks 142 [⟨⟨574203,497664,1090090,944784⟩,3724707,16⟩,
    ⟨⟨740091,497664,1405018,944784⟩,928504,16⟩,
    ⟨⟨592635,497664,1125082,944784⟩,7142288,16⟩,
    ⟨⟨924411,497664,1754938,944784⟩,1549882,16⟩,
    ⟨⟨647931,497664,1230058,944784⟩,617815,16⟩,
    ⟨⟨813819,497664,1544986,944784⟩,6210220,16⟩,
    ⟨⟨979707,497664,1859914,944784⟩,3414017,16⟩,
    ⟨⟨537339,497664,1020106,944784⟩,5278153,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_143 : ChunkSafe 143 :=
  chunk_of_checks 143 [⟨⟨555771,497664,1055098,944784⟩,307126,16⟩,
    ⟨⟨887547,497664,1684954,944784⟩,3103328,16⟩,
    ⟨⟨611067,497664,1160074,944784⟩,2171261,16⟩,
    ⟨⟨942843,497664,1789930,944784⟩,4967463,16⟩,
    ⟨⟨525403,497664,886618,839808⟩,8937,13⟩,
    ⟨⟨691291,497664,1166554,839808⟩,358462,13⟩,
    ⟨⟨709723,497664,1197658,839808⟩,630315,13⟩,
    ⟨⟨599131,497664,1011034,839808⟩,47773,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_144 : ChunkSafe 144 :=
  chunk_of_checks 144 [⟨⟨765019,497664,1290970,839808⟩,397298,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_145 : ChunkSafe 145 :=
  chunk_of_checks 145 []
    (by decide +kernel) (by decide +kernel)

theorem chunk_146 : ChunkSafe 146 :=
  chunk_of_checks 146 [⟨⟨787195,497664,1494442,944784⟩,7798187,16⟩,
    ⟨⟨953083,497664,1809370,944784⟩,5001984,16⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_147 : ChunkSafe 147 :=
  chunk_of_checks 147 [⟨⟨549979,497664,928090,839808⟩,720933,13⟩,
    ⟨⟨715867,497664,1208026,839808⟩,21882,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_148 : ChunkSafe 148 :=
  chunk_of_checks 148 [⟨⟨642139,497664,1083610,839808⟩,1031622,13⟩,
    ⟨⟨973915,497664,1643482,839808⟩,682096,13⟩]
    (by decide +kernel) (by decide +kernel)

theorem chunk_149 : ChunkSafe 149 :=
  chunk_of_checks 149 []
    (by decide +kernel) (by decide +kernel)

theorem span2 : Span 100 150 := by
  have s : Span 100 101 := span_single chunk_100
  have s : Span 100 102 := span_join s (span_single chunk_101)
  have s : Span 100 103 := span_join s (span_single chunk_102)
  have s : Span 100 104 := span_join s (span_single chunk_103)
  have s : Span 100 105 := span_join s (span_single chunk_104)
  have s : Span 100 106 := span_join s (span_single chunk_105)
  have s : Span 100 107 := span_join s (span_single chunk_106)
  have s : Span 100 108 := span_join s (span_single chunk_107)
  have s : Span 100 109 := span_join s (span_single chunk_108)
  have s : Span 100 110 := span_join s (span_single chunk_109)
  have s : Span 100 111 := span_join s (span_single chunk_110)
  have s : Span 100 112 := span_join s (span_single chunk_111)
  have s : Span 100 113 := span_join s (span_single chunk_112)
  have s : Span 100 114 := span_join s (span_single chunk_113)
  have s : Span 100 115 := span_join s (span_single chunk_114)
  have s : Span 100 116 := span_join s (span_single chunk_115)
  have s : Span 100 117 := span_join s (span_single chunk_116)
  have s : Span 100 118 := span_join s (span_single chunk_117)
  have s : Span 100 119 := span_join s (span_single chunk_118)
  have s : Span 100 120 := span_join s (span_single chunk_119)
  have s : Span 100 121 := span_join s (span_single chunk_120)
  have s : Span 100 122 := span_join s (span_single chunk_121)
  have s : Span 100 123 := span_join s (span_single chunk_122)
  have s : Span 100 124 := span_join s (span_single chunk_123)
  have s : Span 100 125 := span_join s (span_single chunk_124)
  have s : Span 100 126 := span_join s (span_single chunk_125)
  have s : Span 100 127 := span_join s (span_single chunk_126)
  have s : Span 100 128 := span_join s (span_single chunk_127)
  have s : Span 100 129 := span_join s (span_single chunk_128)
  have s : Span 100 130 := span_join s (span_single chunk_129)
  have s : Span 100 131 := span_join s (span_single chunk_130)
  have s : Span 100 132 := span_join s (span_single chunk_131)
  have s : Span 100 133 := span_join s (span_single chunk_132)
  have s : Span 100 134 := span_join s (span_single chunk_133)
  have s : Span 100 135 := span_join s (span_single chunk_134)
  have s : Span 100 136 := span_join s (span_single chunk_135)
  have s : Span 100 137 := span_join s (span_single chunk_136)
  have s : Span 100 138 := span_join s (span_single chunk_137)
  have s : Span 100 139 := span_join s (span_single chunk_138)
  have s : Span 100 140 := span_join s (span_single chunk_139)
  have s : Span 100 141 := span_join s (span_single chunk_140)
  have s : Span 100 142 := span_join s (span_single chunk_141)
  have s : Span 100 143 := span_join s (span_single chunk_142)
  have s : Span 100 144 := span_join s (span_single chunk_143)
  have s : Span 100 145 := span_join s (span_single chunk_144)
  have s : Span 100 146 := span_join s (span_single chunk_145)
  have s : Span 100 147 := span_join s (span_single chunk_146)
  have s : Span 100 148 := span_join s (span_single chunk_147)
  have s : Span 100 149 := span_join s (span_single chunk_148)
  have s : Span 100 150 := span_join s (span_single chunk_149)
  exact s

#print axioms span2
end CollatzConjecture.OneFamilyKraftLiveSourceFloorSlices
