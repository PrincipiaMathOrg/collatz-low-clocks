import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10): seventy-three depth-13 merged classes

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map
n-70e7a5cbda). Merged classes of depth at most 12 were
formalized separately (UnifiedMergedRow10, UnifiedMergedRow10Deep,
UnifiedMergedRow10Depth11, UnifiedMergedRow10Depth12). Each class
below is a whole residue class `n = r (mod 8192)` with
r in {87, 112, 279, 317, 546, 692, 727, 1099, 1120, 1292, 1325, 1359, 1546, 1564, 1684, 1735, 1808, 2013, 2020, 2091, 2271, 2296, 2412, 2463, 2501, 2760, 2911, 2965, 3020, 3024, 3114, 3151, 3154, 3229, 3286, 3292, 3356, 3886, 3915, 4034, 4103, 4338, 4402, 4568, 4607, 4727, 4773, 4812, 4874, 5006, 5018, 5602, 5614, 5823, 6250, 6296, 6360, 6501, 6565, 6568, 6740, 6773, 6919, 6923, 6932, 7282, 7362, 7406, 7484, 7664, 7856, 7869, 8061},
disjoint from those and from mali's largest paid row-10 class
`B = 978706 (mod 4718592)`, i.e. `n = 1 (mod 8)` (seven further
minimal depth-13 classes, r in {1857, 2329, 2833, 3321, 4049,
5145, 6049}, are subclasses of it and are excluded), whose two
arms `B` and `9B - 1` meet at equal clock 29 with no helpers, so
the empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 73/8192 of the
row parameter. Identification is by exact recomputation here;
overlap with ternary row-10 classes is not computed, so no net
coverage is claimed. Seventy-three residue classes only: the
rest of row (2,10), both callbacks, and Collatz itself remain
open; Unified Height-1 alone would not prove Collatz. -/

namespace CollatzConjecture.UnifiedMergedRow10Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 87 (mod 8192): B = 51703570 (mod 4831838208), arms meet at
clock 29, endpoint 1381880 + 129140163 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨51703570, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 51703570 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 112 (mod 8192): B = 66449170 (mod 4831838208), arms meet at
clock 29, endpoint 591995 + 43046721 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨66449170, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66449170 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 279 (mod 8192): B = 164949778 (mod 4831838208), arms meet at
clock 29, endpoint 489845 + 14348907 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨164949778, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164949778 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 317 (mod 8192): B = 187363090 (mod 4831838208), arms meet at
clock 29, endpoint 1669214 + 43046721 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨187363090, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187363090 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 546 (mod 8192): B = 322432786 (mod 4831838208), arms meet at
clock 29, endpoint 8617637 + 129140163 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨322432786, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 322432786 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 692 (mod 8192): B = 408547090 (mod 4831838208), arms meet at
clock 29, endpoint 10919207 + 129140163 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨408547090, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 408547090 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 727 (mod 8192): B = 429190930 (mod 4831838208), arms meet at
clock 29, endpoint 3823652 + 43046721 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨429190930, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 429190930 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1099 (mod 8192): B = 648605458 (mod 4831838208), arms meet at
clock 29, endpoint 1926137 + 14348907 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨648605458, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 648605458 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1120 (mod 8192): B = 660991762 (mod 4831838208), arms meet at
clock 29, endpoint 1962920 + 14348907 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨660991762, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 660991762 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1292 (mod 8192): B = 762441490 (mod 4831838208), arms meet at
clock 29, endpoint 6792572 + 43046721 z, no helpers. -/
def route9 : Chain :=
  ⟨⟨762441490, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 762441490 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1325 (mod 8192): B = 781905682 (mod 4831838208), arms meet at
clock 29, endpoint 2321993 + 14348907 z, no helpers. -/
def route10 : Chain :=
  ⟨⟨781905682, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781905682 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1359 (mod 8192): B = 801959698 (mod 4831838208), arms meet at
clock 29, endpoint 21433916 + 129140163 z, no helpers. -/
def route11 : Chain :=
  ⟨⟨801959698, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 801959698 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1546 (mod 8192): B = 912256786 (mod 4831838208), arms meet at
clock 29, endpoint 73145450 + 387420489 z, no helpers. -/
def route12 : Chain :=
  ⟨⟨912256786, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 912256786 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1564 (mod 8192): B = 922873618 (mod 4831838208), arms meet at
clock 29, endpoint 24665573 + 129140163 z, no helpers. -/
def route13 : Chain :=
  ⟨⟨922873618, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 922873618 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1684 (mod 8192): B = 993652498 (mod 4831838208), arms meet at
clock 29, endpoint 26557274 + 129140163 z, no helpers. -/
def route14 : Chain :=
  ⟨⟨993652498, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 993652498 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1735 (mod 8192): B = 1023733522 (mod 4831838208), arms meet at
clock 29, endpoint 3040139 + 14348907 z, no helpers. -/
def route15 : Chain :=
  ⟨⟨1023733522, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1023733522 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1808 (mod 8192): B = 1066790674 (mod 4831838208), arms meet at
clock 29, endpoint 9504011 + 43046721 z, no helpers. -/
def route16 : Chain :=
  ⟨⟨1066790674, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1066790674 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 2013 (mod 8192): B = 1187704594 (mod 4831838208), arms meet at
clock 29, endpoint 10581230 + 43046721 z, no helpers. -/
def route17 : Chain :=
  ⟨⟨1187704594, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187704594 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2020 (mod 8192): B = 1191833362 (mod 4831838208), arms meet at
clock 29, endpoint 10618013 + 43046721 z, no helpers. -/
def route18 : Chain :=
  ⟨⟨1191833362, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1191833362 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2091 (mod 8192): B = 1233710866 (mod 4831838208), arms meet at
clock 29, endpoint 10991099 + 43046721 z, no helpers. -/
def route19 : Chain :=
  ⟨⟨1233710866, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1233710866 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2271 (mod 8192): B = 1339879186 (mod 4831838208), arms meet at
clock 29, endpoint 35810849 + 129140163 z, no helpers. -/
def route20 : Chain :=
  ⟨⟨1339879186, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1339879186 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2296 (mod 8192): B = 1354624786 (mod 4831838208), arms meet at
clock 29, endpoint 12068318 + 43046721 z, no helpers. -/
def route21 : Chain :=
  ⟨⟨1354624786, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1354624786 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2412 (mod 8192): B = 1423044370 (mod 4831838208), arms meet at
clock 29, endpoint 38033597 + 129140163 z, no helpers. -/
def route22 : Chain :=
  ⟨⟨1423044370, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1423044370 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2463 (mod 8192): B = 1453125394 (mod 4831838208), arms meet at
clock 29, endpoint 4315286 + 14348907 z, no helpers. -/
def route23 : Chain :=
  ⟨⟨1453125394, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1453125394 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2501 (mod 8192): B = 1475538706 (mod 4831838208), arms meet at
clock 29, endpoint 13145537 + 43046721 z, no helpers. -/
def route24 : Chain :=
  ⟨⟨1475538706, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1475538706 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 2760 (mod 8192): B = 1628303122 (mod 4831838208), arms meet at
clock 29, endpoint 4835504 + 14348907 z, no helpers. -/
def route25 : Chain :=
  ⟨⟨1628303122, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1628303122 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2911 (mod 8192): B = 1717366546 (mod 4831838208), arms meet at
clock 29, endpoint 15299975 + 43046721 z, no helpers. -/
def route26 : Chain :=
  ⟨⟨1717366546, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1717366546 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 2965 (mod 8192): B = 1749217042 (mod 4831838208), arms meet at
clock 29, endpoint 5194577 + 14348907 z, no helpers. -/
def route27 : Chain :=
  ⟨⟨1749217042, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1749217042 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3020 (mod 8192): B = 1781657362 (mod 4831838208), arms meet at
clock 29, endpoint 47618219 + 129140163 z, no helpers. -/
def route28 : Chain :=
  ⟨⟨1781657362, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1781657362 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3024 (mod 8192): B = 1784016658 (mod 4831838208), arms meet at
clock 29, endpoint 15893759 + 43046721 z, no helpers. -/
def route29 : Chain :=
  ⟨⟨1784016658, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1784016658 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3114 (mod 8192): B = 1837100818 (mod 4831838208), arms meet at
clock 29, endpoint 49100051 + 129140163 z, no helpers. -/
def route30 : Chain :=
  ⟨⟨1837100818, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1837100818 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3151 (mod 8192): B = 1858924306 (mod 4831838208), arms meet at
clock 29, endpoint 16561109 + 43046721 z, no helpers. -/
def route31 : Chain :=
  ⟨⟨1858924306, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1858924306 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3154 (mod 8192): B = 1860693778 (mod 4831838208), arms meet at
clock 29, endpoint 447575564 + 1162261467 z, no helpers. -/
def route32 : Chain :=
  ⟨⟨1860693778, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860693778 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3229 (mod 8192): B = 1904930578 (mod 4831838208), arms meet at
clock 29, endpoint 16970978 + 43046721 z, no helpers. -/
def route33 : Chain :=
  ⟨⟨1904930578, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1904930578 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3286 (mod 8192): B = 1938550546 (mod 4831838208), arms meet at
clock 29, endpoint 51811490 + 129140163 z, no helpers. -/
def route34 : Chain :=
  ⟨⟨1938550546, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1938550546 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3292 (mod 8192): B = 1942089490 (mod 4831838208), arms meet at
clock 29, endpoint 155718227 + 387420489 z, no helpers. -/
def route35 : Chain :=
  ⟨⟨1942089490, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1942089490 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 3356 (mod 8192): B = 1979838226 (mod 4831838208), arms meet at
clock 29, endpoint 17638328 + 43046721 z, no helpers. -/
def route36 : Chain :=
  ⟨⟨1979838226, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1979838226 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 3886 (mod 8192): B = 2292444946 (mod 4831838208), arms meet at
clock 29, endpoint 20423333 + 43046721 z, no helpers. -/
def route37 : Chain :=
  ⟨⟨2292444946, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2292444946 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 3915 (mod 8192): B = 2309549842 (mod 4831838208), arms meet at
clock 29, endpoint 20575721 + 43046721 z, no helpers. -/
def route38 : Chain :=
  ⟨⟨2309549842, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2309549842 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4034 (mod 8192): B = 2379738898 (mod 4831838208), arms meet at
clock 29, endpoint 190809290 + 387420489 z, no helpers. -/
def route39 : Chain :=
  ⟨⟨2379738898, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2379738898 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4103 (mod 8192): B = 2420436754 (mod 4831838208), arms meet at
clock 29, endpoint 7187870 + 14348907 z, no helpers. -/
def route40 : Chain :=
  ⟨⟨2420436754, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2420436754 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4338 (mod 8192): B = 2559045394 (mod 4831838208), arms meet at
clock 29, endpoint 205186223 + 387420489 z, no helpers. -/
def route41 : Chain :=
  ⟨⟨2559045394, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2559045394 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4402 (mod 8192): B = 2596794130 (mod 4831838208), arms meet at
clock 29, endpoint 23134772 + 43046721 z, no helpers. -/
def route42 : Chain :=
  ⟨⟨2596794130, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2596794130 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4568 (mod 8192): B = 2694704914 (mod 4831838208), arms meet at
clock 29, endpoint 72021170 + 129140163 z, no helpers. -/
def route43 : Chain :=
  ⟨⟨2694704914, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2694704914 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4607 (mod 8192): B = 2717708050 (mod 4831838208), arms meet at
clock 29, endpoint 24211991 + 43046721 z, no helpers. -/
def route44 : Chain :=
  ⟨⟨2717708050, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2717708050 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4727 (mod 8192): B = 2788486930 (mod 4831838208), arms meet at
clock 29, endpoint 223583024 + 387420489 z, no helpers. -/
def route45 : Chain :=
  ⟨⟨2788486930, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2788486930 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 4773 (mod 8192): B = 2815618834 (mod 4831838208), arms meet at
clock 29, endpoint 75252827 + 129140163 z, no helpers. -/
def route46 : Chain :=
  ⟨⟨2815618834, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2815618834 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4812 (mod 8192): B = 2838621970 (mod 4831838208), arms meet at
clock 29, endpoint 25289210 + 43046721 z, no helpers. -/
def route47 : Chain :=
  ⟨⟨2838621970, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2838621970 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 4874 (mod 8192): B = 2875191058 (mod 4831838208), arms meet at
clock 29, endpoint 76845008 + 129140163 z, no helpers. -/
def route48 : Chain :=
  ⟨⟨2875191058, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2875191058 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5006 (mod 8192): B = 2953047826 (mod 4831838208), arms meet at
clock 29, endpoint 78925880 + 129140163 z, no helpers. -/
def route49 : Chain :=
  ⟨⟨2953047826, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2953047826 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5018 (mod 8192): B = 2960125714 (mod 4831838208), arms meet at
clock 29, endpoint 237345149 + 387420489 z, no helpers. -/
def route50 : Chain :=
  ⟨⟨2960125714, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2960125714 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5602 (mod 8192): B = 3304582930 (mod 4831838208), arms meet at
clock 29, endpoint 88321331 + 129140163 z, no helpers. -/
def route51 : Chain :=
  ⟨⟨3304582930, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3304582930 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5614 (mod 8192): B = 3311660818 (mod 4831838208), arms meet at
clock 29, endpoint 88510502 + 129140163 z, no helpers. -/
def route52 : Chain :=
  ⟨⟨3311660818, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3311660818 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5823 (mod 8192): B = 3434934034 (mod 4831838208), arms meet at
clock 29, endpoint 30601739 + 43046721 z, no helpers. -/
def route53 : Chain :=
  ⟨⟨3434934034, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3434934034 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 6250 (mod 8192): B = 3686788882 (mod 4831838208), arms meet at
clock 29, endpoint 98536520 + 129140163 z, no helpers. -/
def route54 : Chain :=
  ⟨⟨3686788882, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3686788882 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 6296 (mod 8192): B = 3713920786 (mod 4831838208), arms meet at
clock 29, endpoint 297785018 + 387420489 z, no helpers. -/
def route55 : Chain :=
  ⟨⟨3713920786, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3713920786 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 6360 (mod 8192): B = 3751669522 (mod 4831838208), arms meet at
clock 29, endpoint 33423527 + 43046721 z, no helpers. -/
def route56 : Chain :=
  ⟨⟨3751669522, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3751669522 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6501 (mod 8192): B = 3834834706 (mod 4831838208), arms meet at
clock 29, endpoint 307479989 + 387420489 z, no helpers. -/
def route57 : Chain :=
  ⟨⟨3834834706, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3834834706 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6565 (mod 8192): B = 3872583442 (mod 4831838208), arms meet at
clock 29, endpoint 34500746 + 43046721 z, no helpers. -/
def route58 : Chain :=
  ⟨⟨3872583442, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3872583442 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6568 (mod 8192): B = 3874352914 (mod 4831838208), arms meet at
clock 29, endpoint 931945763 + 1162261467 z, no helpers. -/
def route59 : Chain :=
  ⟨⟨3874352914, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3874352914 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6740 (mod 8192): B = 3975802642 (mod 4831838208), arms meet at
clock 29, endpoint 106260968 + 129140163 z, no helpers. -/
def route60 : Chain :=
  ⟨⟨3975802642, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3975802642 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6773 (mod 8192): B = 3995266834 (mod 4831838208), arms meet at
clock 29, endpoint 961030676 + 1162261467 z, no helpers. -/
def route61 : Chain :=
  ⟨⟨3995266834, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3995266834 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6919 (mod 8192): B = 4081381138 (mod 4831838208), arms meet at
clock 29, endpoint 36360920 + 43046721 z, no helpers. -/
def route62 : Chain :=
  ⟨⟨4081381138, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4081381138 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6923 (mod 8192): B = 4083740434 (mod 4831838208), arms meet at
clock 29, endpoint 12127313 + 14348907 z, no helpers. -/
def route63 : Chain :=
  ⟨⟨4083740434, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083740434 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6932 (mod 8192): B = 4089048850 (mod 4831838208), arms meet at
clock 29, endpoint 327863072 + 387420489 z, no helpers. -/
def route64 : Chain :=
  ⟨⟨4089048850, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4089048850 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7282 (mod 8192): B = 4295487250 (mod 4831838208), arms meet at
clock 29, endpoint 114805154 + 129140163 z, no helpers. -/
def route65 : Chain :=
  ⟨⟨4295487250, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4295487250 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7362 (mod 8192): B = 4342673170 (mod 4831838208), arms meet at
clock 29, endpoint 116066288 + 129140163 z, no helpers. -/
def route66 : Chain :=
  ⟨⟨4342673170, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4342673170 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7406 (mod 8192): B = 4368625426 (mod 4831838208), arms meet at
clock 29, endpoint 38919971 + 43046721 z, no helpers. -/
def route67 : Chain :=
  ⟨⟨4368625426, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4368625426 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7484 (mod 8192): B = 4414631698 (mod 4831838208), arms meet at
clock 29, endpoint 39329840 + 43046721 z, no helpers. -/
def route68 : Chain :=
  ⟨⟨4414631698, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4414631698 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7664 (mod 8192): B = 4520800018 (mod 4831838208), arms meet at
clock 29, endpoint 120827072 + 129140163 z, no helpers. -/
def route69 : Chain :=
  ⟨⟨4520800018, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4520800018 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7856 (mod 8192): B = 4634046226 (mod 4831838208), arms meet at
clock 29, endpoint 13761533 + 14348907 z, no helpers. -/
def route70 : Chain :=
  ⟨⟨4634046226, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4634046226 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7869 (mod 8192): B = 4641713938 (mod 4831838208), arms meet at
clock 29, endpoint 124058729 + 129140163 z, no helpers. -/
def route71 : Chain :=
  ⟨⟨4641713938, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4641713938 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 8061 (mod 8192): B = 4754960146 (mod 4831838208), arms meet at
clock 29, endpoint 14120606 + 14348907 z, no helpers. -/
def route72 : Chain :=
  ⟨⟨4754960146, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4754960146 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10Depth13
