import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9) depth 15: 150 merged classes

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15 excluding subclasses
of mali's largest paid row-9 class `n = 2 (mod 4)` (40 excluded):
n = 377, 399, 1125, 1252, 1487, 1508, 1643, 2172, 2241, 2411, 2948, 3189, 3231, 3261, 3487, 3924, 3933, 4093, 4164, 4420, 4619, 4631, 4927, 5127, 5465, 5721, 5975, 6143, 6356, 6369, 6399, 6821, 7021, 8829, 8900, 9041, 9084, 9085, 9340, 10172, 10219, 10525, 10879, 11189, 11345, 11397, 11501, 11741, 11997, 12217, 12561, 12619, 12817, 12887, 13028, 13141, 13239, 13524, 13707, 13863, 13933, 14187, 14372, 14556, 14843, 15007, 15077, 15324, 15531, 15573, 15815, 15940, 16175, 16260, 16351, 16477, 16481, 17099, 17116, 17143, 17381, 17919, 18239, 18727, 19084, 19205, 19461, 19531, 19681, 19855, 19905, 20025, 20055, 20281, 20605, 20619, 20875, 20887, 21101, 21148, 21284, 21949, 22007, 22159, 22233, 22741, 23263, 23413, 23517, 23589, 23815, 23837, 23900, 23941, 24337, 24657, 24761, 24903, 25623, 25852, 25879, 26127, 26699, 26753, 27701, 27708, 28295, 28389, 28452, 28719, 28764, 28861, 29124, 29284, 29967, 30007, 30415, 30431, 30727, 30981, 31103, 31263, 31321, 31801, 31815, 32071, 32212, 32257, 32325, 32591 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 30, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 150/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 377 (mod 32768): B = 111423250 (mod 9663676416), clock 30, endpoint 496334 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨111423250, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111423250 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 399 (mod 32768): B = 117911314 (mod 9663676416), clock 30, endpoint 1575704 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨117911314, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117911314 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1125 (mod 32768): B = 332017426 (mod 9663676416), clock 30, endpoint 4436903 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨332017426, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 332017426 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1252 (mod 32768): B = 369471250 (mod 9663676416), clock 30, endpoint 14812247 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨369471250, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 369471250 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1487 (mod 32768): B = 438775570 (mod 9663676416), clock 30, endpoint 17590682 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨438775570, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 438775570 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1508 (mod 32768): B = 444968722 (mod 9663676416), clock 30, endpoint 1982108 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨444968722, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 444968722 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1643 (mod 32768): B = 484781842 (mod 9663676416), clock 30, endpoint 6478364 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨484781842, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 484781842 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2172 (mod 32768): B = 640790290 (mod 9663676416), clock 30, endpoint 8563178 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨640790290, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 640790290 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 2241 (mod 32768): B = 661139218 (mod 9663676416), clock 30, endpoint 26505326 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨661139218, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 661139218 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 2411 (mod 32768): B = 711274258 (mod 9663676416), clock 30, endpoint 28515260 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨711274258, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 711274258 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 2948 (mod 32768): B = 869642002 (mod 9663676416), clock 30, endpoint 34864283 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨869642002, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 869642002 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3189 (mod 32768): B = 940715794 (mod 9663676416), clock 30, endpoint 12571220 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨940715794, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 940715794 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3231 (mod 32768): B = 953102098 (mod 9663676416), clock 30, endpoint 38210231 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨953102098, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 953102098 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3261 (mod 32768): B = 961949458 (mod 9663676416), clock 30, endpoint 4284992 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨961949458, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 961949458 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3487 (mod 32768): B = 1028599570 (mod 9663676416), clock 30, endpoint 4581884 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨1028599570, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1028599570 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3924 (mod 32768): B = 1157476114 (mod 9663676416), clock 30, endpoint 15467888 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨1157476114, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1157476114 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3933 (mod 32768): B = 1160130322 (mod 9663676416), clock 30, endpoint 15503357 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨1160130322, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1160130322 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4093 (mod 32768): B = 1207316242 (mod 9663676416), clock 30, endpoint 145205318 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨1207316242, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1207316242 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4164 (mod 32768): B = 1228254994 (mod 9663676416), clock 30, endpoint 49241216 + 387420489 z. -/
def route18 : Chain :=
  ⟨⟨1228254994, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1228254994 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4420 (mod 32768): B = 1303752466 (mod 9663676416), clock 30, endpoint 5807549 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨1303752466, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1303752466 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4619 (mod 32768): B = 1362439954 (mod 9663676416), clock 30, endpoint 6068972 + 43046721 z. -/
def route20 : Chain :=
  ⟨⟨1362439954, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1362439954 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4631 (mod 32768): B = 1365978898 (mod 9663676416), clock 30, endpoint 18254207 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨1365978898, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1365978898 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4927 (mod 32768): B = 1453272850 (mod 9663676416), clock 30, endpoint 58262267 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨1453272850, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1453272850 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5127 (mod 32768): B = 1512255250 (mod 9663676416), clock 30, endpoint 6736322 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨1512255250, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1512255250 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5465 (mod 32768): B = 1611935506 (mod 9663676416), clock 30, endpoint 64623116 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨1611935506, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1611935506 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5721 (mod 32768): B = 1687432978 (mod 9663676416), clock 30, endpoint 7516649 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨1687432978, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1687432978 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5975 (mod 32768): B = 1762340626 (mod 9663676416), clock 30, endpoint 7850324 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨1762340626, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1762340626 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6143 (mod 32768): B = 1811885842 (mod 9663676416), clock 30, endpoint 72639200 + 387420489 z. -/
def route27 : Chain :=
  ⟨⟨1811885842, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1811885842 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6356 (mod 32768): B = 1874702098 (mod 9663676416), clock 30, endpoint 25052510 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨1874702098, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1874702098 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6369 (mod 32768): B = 1878535954 (mod 9663676416), clock 30, endpoint 75311228 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨1878535954, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1878535954 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6399 (mod 32768): B = 1887383314 (mod 9663676416), clock 30, endpoint 8407325 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨1887383314, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1887383314 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 6821 (mod 32768): B = 2011836178 (mod 9663676416), clock 30, endpoint 725897558 + 3486784401 z. -/
def route31 : Chain :=
  ⟨⟨2011836178, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2011836178 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7021 (mod 32768): B = 2070818578 (mod 9663676416), clock 30, endpoint 9224435 + 43046721 z. -/
def route32 : Chain :=
  ⟨⟨2070818578, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2070818578 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 8829 (mod 32768): B = 2604019474 (mod 9663676416), clock 30, endpoint 104396141 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨2604019474, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2604019474 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 8900 (mod 32768): B = 2624958226 (mod 9663676416), clock 30, endpoint 35078528 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨2624958226, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2624958226 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 9041 (mod 32768): B = 2666540818 (mod 9663676416), clock 30, endpoint 35634215 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨2666540818, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2666540818 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 9084 (mod 32768): B = 2679222034 (mod 9663676416), clock 30, endpoint 107411042 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨2679222034, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679222034 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 9085 (mod 32768): B = 2679516946 (mod 9663676416), clock 30, endpoint 11935874 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨2679516946, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2679516946 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 9340 (mod 32768): B = 2754719506 (mod 9663676416), clock 30, endpoint 12270863 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨2754719506, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2754719506 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 10172 (mod 32768): B = 3000086290 (mod 9663676416), clock 30, endpoint 360823835 + 1162261467 z. -/
def route39 : Chain :=
  ⟨⟨3000086290, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3000086290 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 10219 (mod 32768): B = 3013947154 (mod 9663676416), clock 30, endpoint 40276766 + 129140163 z. -/
def route40 : Chain :=
  ⟨⟨3013947154, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3013947154 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 10525 (mod 32768): B = 3104190226 (mod 9663676416), clock 30, endpoint 124448177 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨3104190226, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3104190226 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 10879 (mod 32768): B = 3208589074 (mod 9663676416), clock 30, endpoint 42877856 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨3208589074, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3208589074 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 11189 (mod 32768): B = 3300011794 (mod 9663676416), clock 30, endpoint 3572065919 + 10460353203 z. -/
def route43 : Chain :=
  ⟨⟨3300011794, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3300011794 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 11345 (mod 32768): B = 3346018066 (mod 9663676416), clock 30, endpoint 134143148 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨3346018066, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3346018066 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 11397 (mod 32768): B = 3361353490 (mod 9663676416), clock 30, endpoint 44919317 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨3361353490, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3361353490 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 11501 (mod 32768): B = 3392024338 (mod 9663676416), clock 30, endpoint 45329186 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨3392024338, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3392024338 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 11741 (mod 32768): B = 3462803218 (mod 9663676416), clock 30, endpoint 138825110 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨3462803218, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3462803218 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 11997 (mod 32768): B = 3538300690 (mod 9663676416), clock 30, endpoint 15761315 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨3538300690, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538300690 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 12217 (mod 32768): B = 3603181330 (mod 9663676416), clock 30, endpoint 48150974 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨3603181330, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3603181330 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 12561 (mod 32768): B = 3704631058 (mod 9663676416), clock 30, endpoint 148520081 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨3704631058, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3704631058 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 12619 (mod 32768): B = 3721735954 (mod 9663676416), clock 30, endpoint 16578425 + 43046721 z. -/
def route51 : Chain :=
  ⟨⟨3721735954, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3721735954 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 12817 (mod 32768): B = 3780128530 (mod 9663676416), clock 30, endpoint 16838534 + 43046721 z. -/
def route52 : Chain :=
  ⟨⟨3780128530, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3780128530 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 12887 (mod 32768): B = 3800772370 (mod 9663676416), clock 30, endpoint 50791475 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨3800772370, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3800772370 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 13028 (mod 32768): B = 3842354962 (mod 9663676416), clock 30, endpoint 51347162 + 129140163 z. -/
def route54 : Chain :=
  ⟨⟨3842354962, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3842354962 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 13141 (mod 32768): B = 3875680018 (mod 9663676416), clock 30, endpoint 51792500 + 129140163 z. -/
def route55 : Chain :=
  ⟨⟨3875680018, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3875680018 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 13239 (mod 32768): B = 3904581394 (mod 9663676416), clock 30, endpoint 1408825487 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨3904581394, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3904581394 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 13524 (mod 32768): B = 3988631314 (mod 9663676416), clock 30, endpoint 17767307 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨3988631314, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3988631314 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 13707 (mod 32768): B = 4042600210 (mod 9663676416), clock 30, endpoint 54023132 + 129140163 z. -/
def route58 : Chain :=
  ⟨⟨4042600210, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4042600210 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 13863 (mod 32768): B = 4088606482 (mod 9663676416), clock 30, endpoint 18212645 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨4088606482, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4088606482 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 13933 (mod 32768): B = 4109250322 (mod 9663676416), clock 30, endpoint 54913808 + 129140163 z. -/
def route60 : Chain :=
  ⟨⟨4109250322, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4109250322 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 14187 (mod 32768): B = 4184157970 (mod 9663676416), clock 30, endpoint 55914833 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨4184157970, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4184157970 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14372 (mod 32768): B = 4238716690 (mod 9663676416), clock 30, endpoint 18881309 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨4238716690, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4238716690 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 14556 (mod 32768): B = 4292980498 (mod 9663676416), clock 30, endpoint 57369080 + 129140163 z. -/
def route63 : Chain :=
  ⟨⟨4292980498, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4292980498 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 14843 (mod 32768): B = 4377620242 (mod 9663676416), clock 30, endpoint 6500018 + 14348907 z. -/
def route64 : Chain :=
  ⟨⟨4377620242, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4377620242 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 15007 (mod 32768): B = 4425985810 (mod 9663676416), clock 30, endpoint 59146490 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨4425985810, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4425985810 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 15077 (mod 32768): B = 4446629650 (mod 9663676416), clock 30, endpoint 178267088 + 387420489 z. -/
def route66 : Chain :=
  ⟨⟨4446629650, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4446629650 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 15324 (mod 32768): B = 4519472914 (mod 9663676416), clock 30, endpoint 6710645 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨4519472914, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4519472914 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15531 (mod 32768): B = 4580519698 (mod 9663676416), clock 30, endpoint 20403866 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨4580519698, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4580519698 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15573 (mod 32768): B = 4592906002 (mod 9663676416), clock 30, endpoint 61377122 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨4592906002, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4592906002 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 15815 (mod 32768): B = 4664274706 (mod 9663676416), clock 30, endpoint 20776952 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨4664274706, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4664274706 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 15940 (mod 32768): B = 4701138706 (mod 9663676416), clock 30, endpoint 62823485 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨4701138706, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4701138706 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 16175 (mod 32768): B = 4770443026 (mod 9663676416), clock 30, endpoint 63749630 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨4770443026, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4770443026 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 16260 (mod 32768): B = 4795510546 (mod 9663676416), clock 30, endpoint 64084619 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨4795510546, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4795510546 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 16351 (mod 32768): B = 4822347538 (mod 9663676416), clock 30, endpoint 21481085 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨4822347538, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4822347538 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 16477 (mod 32768): B = 4859506450 (mod 9663676416), clock 30, endpoint 64939826 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨4859506450, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4859506450 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 16481 (mod 32768): B = 4860686098 (mod 9663676416), clock 30, endpoint 194866769 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨4860686098, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4860686098 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 17099 (mod 32768): B = 5042941714 (mod 9663676416), clock 30, endpoint 67391156 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨5042941714, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5042941714 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 17116 (mod 32768): B = 5047955218 (mod 9663676416), clock 30, endpoint 22486052 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨5047955218, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5047955218 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 17143 (mod 32768): B = 5055917842 (mod 9663676416), clock 30, endpoint 22521521 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨5055917842, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5055917842 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 17381 (mod 32768): B = 5126106898 (mod 9663676416), clock 30, endpoint 616522772 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨5126106898, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5126106898 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 17919 (mod 32768): B = 5284769554 (mod 9663676416), clock 30, endpoint 70622813 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨5284769554, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5284769554 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 18239 (mod 32768): B = 5379141394 (mod 9663676416), clock 30, endpoint 71883947 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨5379141394, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5379141394 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 18727 (mod 32768): B = 5523058450 (mod 9663676416), clock 30, endpoint 24602393 + 43046721 z. -/
def route83 : Chain :=
  ⟨⟨5523058450, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5523058450 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 19084 (mod 32768): B = 5628342034 (mod 9663676416), clock 30, endpoint 2785709 + 4782969 z. -/
def route84 : Chain :=
  ⟨⟨5628342034, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5628342034 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 19205 (mod 32768): B = 5664026386 (mod 9663676416), clock 30, endpoint 227072990 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨5664026386, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5664026386 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 19461 (mod 32768): B = 5739523858 (mod 9663676416), clock 30, endpoint 25566635 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨5739523858, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5739523858 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 19531 (mod 32768): B = 5760167698 (mod 9663676416), clock 30, endpoint 76975778 + 129140163 z. -/
def route87 : Chain :=
  ⟨⟨5760167698, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5760167698 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 19681 (mod 32768): B = 5804404498 (mod 9663676416), clock 30, endpoint 77566934 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨5804404498, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804404498 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 19855 (mod 32768): B = 5855719186 (mod 9663676416), clock 30, endpoint 234758027 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨5855719186, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5855719186 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 19905 (mod 32768): B = 5870464786 (mod 9663676416), clock 30, endpoint 235349183 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨5870464786, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870464786 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 20025 (mod 32768): B = 5905854226 (mod 9663676416), clock 30, endpoint 236767961 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨5905854226, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905854226 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 20055 (mod 32768): B = 5914701586 (mod 9663676416), clock 30, endpoint 26346962 + 43046721 z. -/
def route92 : Chain :=
  ⟨⟨5914701586, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914701586 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 20281 (mod 32768): B = 5981351698 (mod 9663676416), clock 30, endpoint 26643854 + 43046721 z. -/
def route93 : Chain :=
  ⟨⟨5981351698, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5981351698 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 20605 (mod 32768): B = 6076903186 (mod 9663676416), clock 30, endpoint 81208460 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨6076903186, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076903186 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 20619 (mod 32768): B = 6081031954 (mod 9663676416), clock 30, endpoint 243790904 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨6081031954, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6081031954 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 20875 (mod 32768): B = 6156529426 (mod 9663676416), clock 30, endpoint 27424181 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨6156529426, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6156529426 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 20887 (mod 32768): B = 6160068370 (mod 9663676416), clock 30, endpoint 740878508 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨6160068370, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6160068370 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 21101 (mod 32768): B = 6223179538 (mod 9663676416), clock 30, endpoint 27721073 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨6223179538, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6223179538 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 21148 (mod 32768): B = 6237040402 (mod 9663676416), clock 30, endpoint 9260939 + 14348907 z. -/
def route99 : Chain :=
  ⟨⟨6237040402, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6237040402 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 21284 (mod 32768): B = 6277148434 (mod 9663676416), clock 30, endpoint 83884430 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨6277148434, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6277148434 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 21949 (mod 32768): B = 6473264914 (mod 9663676416), clock 30, endpoint 28835075 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨6473264914, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6473264914 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 22007 (mod 32768): B = 6490369810 (mod 9663676416), clock 30, endpoint 28911269 + 43046721 z. -/
def route102 : Chain :=
  ⟨⟨6490369810, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6490369810 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 22159 (mod 32768): B = 6535196434 (mod 9663676416), clock 30, endpoint 785995589 + 1162261467 z. -/
def route103 : Chain :=
  ⟨⟨6535196434, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6535196434 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 22233 (mod 32768): B = 6557019922 (mod 9663676416), clock 30, endpoint 29208161 + 43046721 z. -/
def route104 : Chain :=
  ⟨⟨6557019922, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6557019922 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 22741 (mod 32768): B = 6706835218 (mod 9663676416), clock 30, endpoint 29875511 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨6706835218, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6706835218 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 23263 (mod 32768): B = 6860779282 (mod 9663676416), clock 30, endpoint 91683758 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨6860779282, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6860779282 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 23413 (mod 32768): B = 6905016082 (mod 9663676416), clock 30, endpoint 92274914 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨6905016082, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6905016082 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 23517 (mod 32768): B = 6935686930 (mod 9663676416), clock 30, endpoint 92684783 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨6935686930, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6935686930 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 23589 (mod 32768): B = 6956920594 (mod 9663676416), clock 30, endpoint 30989513 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨6956920594, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6956920594 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 23815 (mod 32768): B = 7023570706 (mod 9663676416), clock 30, endpoint 31286405 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨7023570706, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7023570706 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 23837 (mod 32768): B = 7030058770 (mod 9663676416), clock 30, endpoint 93945917 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨7030058770, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030058770 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 23900 (mod 32768): B = 7048638226 (mod 9663676416), clock 30, endpoint 31398068 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨7048638226, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7048638226 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 23941 (mod 32768): B = 7060729618 (mod 9663676416), clock 30, endpoint 94355786 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨7060729618, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7060729618 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 24337 (mod 32768): B = 7177514770 (mod 9663676416), clock 30, endpoint 95916440 + 129140163 z. -/
def route114 : Chain :=
  ⟨⟨7177514770, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7177514770 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 24657 (mod 32768): B = 7271886610 (mod 9663676416), clock 30, endpoint 97177574 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨7271886610, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7271886610 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 24761 (mod 32768): B = 7302557458 (mod 9663676416), clock 30, endpoint 97587443 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨7302557458, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7302557458 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 24903 (mod 32768): B = 7344434962 (mod 9663676416), clock 30, endpoint 98147072 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨7344434962, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7344434962 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 25623 (mod 32768): B = 7556771602 (mod 9663676416), clock 30, endpoint 302953871 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨7556771602, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7556771602 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 25852 (mod 32768): B = 7624306450 (mod 9663676416), clock 30, endpoint 33962375 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨7624306450, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7624306450 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 25879 (mod 32768): B = 7632269074 (mod 9663676416), clock 30, endpoint 33997844 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨7632269074, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7632269074 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 26127 (mod 32768): B = 7705407250 (mod 9663676416), clock 30, endpoint 102970910 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨7705407250, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7705407250 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 26699 (mod 32768): B = 7874096914 (mod 9663676416), clock 30, endpoint 35075063 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨7874096914, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7874096914 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 26753 (mod 32768): B = 7890022162 (mod 9663676416), clock 30, endpoint 25621434911 + 31381059609 z. -/
def route123 : Chain :=
  ⟨⟨7890022162, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7890022162 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 27701 (mod 32768): B = 8169598738 (mod 9663676416), clock 30, endpoint 109174115 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨8169598738, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8169598738 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 27708 (mod 32768): B = 8171663122 (mod 9663676416), clock 30, endpoint 12133523 + 14348907 z. -/
def route125 : Chain :=
  ⟨⟨8171663122, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8171663122 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 28295 (mod 32768): B = 8344776466 (mod 9663676416), clock 30, endpoint 111515096 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨8344776466, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8344776466 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 28389 (mod 32768): B = 8372498194 (mod 9663676416), clock 30, endpoint 111885554 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨8372498194, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8372498194 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 28452 (mod 32768): B = 8391077650 (mod 9663676416), clock 30, endpoint 37377947 + 43046721 z. -/
def route128 : Chain :=
  ⟨⟨8391077650, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8391077650 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 28719 (mod 32768): B = 8469819154 (mod 9663676416), clock 30, endpoint 113186099 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨8469819154, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8469819154 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 28764 (mod 32768): B = 8483090194 (mod 9663676416), clock 30, endpoint 37787816 + 43046721 z. -/
def route130 : Chain :=
  ⟨⟨8483090194, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8483090194 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 28861 (mod 32768): B = 8511696658 (mod 9663676416), clock 30, endpoint 113745728 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨8511696658, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8511696658 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 29124 (mod 32768): B = 8589258514 (mod 9663676416), clock 30, endpoint 114782222 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨8589258514, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8589258514 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 29284 (mod 32768): B = 8636444434 (mod 9663676416), clock 30, endpoint 1038715103 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨8636444434, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8636444434 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 29967 (mod 32768): B = 8837869330 (mod 9663676416), clock 30, endpoint 354313568 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨8837869330, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8837869330 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 30007 (mod 32768): B = 8849665810 (mod 9663676416), clock 30, endpoint 39420722 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨8849665810, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8849665810 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 30415 (mod 32768): B = 8969989906 (mod 9663676416), clock 30, endpoint 119870111 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨8969989906, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8969989906 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 30431 (mod 32768): B = 8974708498 (mod 9663676416), clock 30, endpoint 39977723 + 43046721 z. -/
def route137 : Chain :=
  ⟨⟨8974708498, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8974708498 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 30727 (mod 32768): B = 9062002450 (mod 9663676416), clock 30, endpoint 121099718 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨9062002450, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9062002450 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 30981 (mod 32768): B = 9136910098 (mod 9663676416), clock 30, endpoint 122100743 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨9136910098, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9136910098 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 31103 (mod 32768): B = 9172889362 (mod 9663676416), clock 30, endpoint 122581550 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨9172889362, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9172889362 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 31263 (mod 32768): B = 9220075282 (mod 9663676416), clock 30, endpoint 1108909055 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨9220075282, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9220075282 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 31321 (mod 32768): B = 9237180178 (mod 9663676416), clock 30, endpoint 123440699 + 129140163 z. -/
def route142 : Chain :=
  ⟨⟨9237180178, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9237180178 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 31801 (mod 32768): B = 9378737938 (mod 9663676416), clock 30, endpoint 125332400 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨9378737938, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9378737938 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 31815 (mod 32768): B = 9382866706 (mod 9663676416), clock 30, endpoint 376162724 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨9382866706, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9382866706 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 32071 (mod 32768): B = 9458364178 (mod 9663676416), clock 30, endpoint 42132161 + 43046721 z. -/
def route145 : Chain :=
  ⟨⟨9458364178, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9458364178 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 32212 (mod 32768): B = 9499946770 (mod 9663676416), clock 30, endpoint 42317390 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨9499946770, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9499946770 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 32257 (mod 32768): B = 9513217810 (mod 9663676416), clock 30, endpoint 381388547 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨9513217810, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9513217810 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 32325 (mod 32768): B = 9533271826 (mod 9663676416), clock 30, endpoint 42465836 + 43046721 z. -/
def route148 : Chain :=
  ⟨⟨9533271826, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9533271826 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 32591 (mod 32768): B = 9611718418 (mod 9663676416), clock 30, endpoint 385337474 + 387420489 z. -/
def route149 : Chain :=
  ⟨⟨9611718418, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9611718418 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Depth15
