import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,11) depth 17: 178 merged classes

Row (2,11) is `B = 93970 + 1179648 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow11Depth16 n-5bdede9288 and earlier batches); these are the
minimal equal-clock merged classes at depth 17, excluding largest
subclasses:
n = 611, 1577, 2419, 2569, 3066, 3977, 4329, 4562, 5619, 6138, 8306, 8371, 8639, 8787, 9795, 10109, 10763, 11575, 12025, 13513, 13874, 14514, 14835, 16306, 19257, 20585, 21481, 22605, 23090, 23465, 24233, 24811, 25219, 25458, 26790, 27197, 28009, 28011, 28530, 29990, 31195, 32233, 32987, 33010, 33801, 35153, 36409, 36945, 37227, 37898, 39019, 39206, 39287, 39603, 40021, 40201, 40450, 40627, 40895, 41225, 41919, 42203, 47115, 47593, 47883, 50307, 51628, 52095, 52821, 52914, 53561, 55283, 56114, 57067, 58091, 58537, 58547, 61035, 61993, 62371, 62839, 63037, 63573, 63657, 64077, 64789, 65330, 65385, 66839, 66981, 67122, 68083, 72041, 72221, 73465, 73553, 73961, 74667, 75273, 75547, 77525, 77675, 79427, 79654, 81419, 81897, 82598, 82651, 82751, 83731, 83930, 84198, 85170, 85442, 85641, 86194, 86659, 86707, 87401, 88889, 89138, 89193, 90150, 90475, 90761, 92083, 92454, 93698, 93865, 95451, 95843, 96561, 96937, 97905, 97993, 98409, 98835, 99635, 99917, 101311, 101804, 101851, 102875, 103103, 103113, 103811, 105778, 105809, 105842, 106833, 106835, 107099, 107530, 107605, 107945, 107991, 110997, 111113, 111501, 112978, 112981, 113065, 113485, 113977, 114995, 116033, 116747, 116843, 117483, 118578, 119273, 119275, 120274, 120963, 122445, 122459, 126059, 129629 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 34, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 178/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-11 class `n = 59 (mod 64)` (further depth-17
minimal classes excluded as largest subclasses are listed in the note). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow11Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 611 (mod 131072): B = 720858898 (mod 154618822656), clock 34, endpoint 5418659 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨720858898, 154618822656⟩, 34, [], 34⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 720858898 154618822656 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1577 (mod 131072): B = 1860398866 (mod 154618822656), clock 34, endpoint 4661507 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨1860398866, 154618822656⟩, 34, [], 34⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1860398866 154618822656 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2419 (mod 131072): B = 2853662482 (mod 154618822656), clock 34, endpoint 7150277 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨2853662482, 154618822656⟩, 34, [], 34⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2853662482 154618822656 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2569 (mod 131072): B = 3030609682 (mod 154618822656), clock 34, endpoint 68342798 + 3486784401 z. -/
def route3 : Chain :=
  ⟨⟨3030609682, 154618822656⟩, 34, [], 34⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3030609682 154618822656 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3066 (mod 131072): B = 3616894738 (mod 154618822656), clock 34, endpoint 9062669 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨3616894738, 154618822656⟩, 34, [], 34⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3616894738 154618822656 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 3977 (mod 131072): B = 4691554066 (mod 154618822656), clock 34, endpoint 11755388 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨4691554066, 154618822656⟩, 34, [], 34⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4691554066 154618822656 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 4329 (mod 131072): B = 5106790162 (mod 154618822656), clock 34, endpoint 12795824 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨5106790162, 154618822656⟩, 34, [], 34⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5106790162 154618822656 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 4562 (mod 131072): B = 5381648146 (mod 154618822656), clock 34, endpoint 13484522 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨5381648146, 154618822656⟩, 34, [], 34⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5381648146 154618822656 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 5619 (mod 131072): B = 6628536082 (mod 154618822656), clock 34, endpoint 5536262 + 129140163 z. -/
def route8 : Chain :=
  ⟨⟨6628536082, 154618822656⟩, 34, [], 34⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6628536082 154618822656 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 6138 (mod 131072): B = 7240773394 (mod 154618822656), clock 34, endpoint 54428510 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨7240773394, 154618822656⟩, 34, [], 34⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7240773394 154618822656 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 8306 (mod 131072): B = 9798250258 (mod 154618822656), clock 34, endpoint 24550976 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨9798250258, 154618822656⟩, 34, [], 34⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9798250258 154618822656 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 8371 (mod 131072): B = 9874927378 (mod 154618822656), clock 34, endpoint 8247701 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨9874927378, 154618822656⟩, 34, [], 34⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9874927378 154618822656 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 8639 (mod 131072): B = 10191073042 (mod 154618822656), clock 34, endpoint 25535252 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨10191073042, 154618822656⟩, 34, [], 34⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10191073042 154618822656 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 8787 (mod 131072): B = 10365660946 (mod 154618822656), clock 34, endpoint 8657570 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨10365660946, 154618822656⟩, 34, [], 34⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10365660946 154618822656 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 9795 (mod 131072): B = 11554746130 (mod 154618822656), clock 34, endpoint 28952138 + 387420489 z. -/
def route14 : Chain :=
  ⟨⟨11554746130, 154618822656⟩, 34, [], 34⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11554746130 154618822656 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 10109 (mod 131072): B = 11925155602 (mod 154618822656), clock 34, endpoint 29880254 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨11925155602, 154618822656⟩, 34, [], 34⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11925155602 154618822656 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 10763 (mod 131072): B = 12696645394 (mod 154618822656), clock 34, endpoint 31813337 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨12696645394, 154618822656⟩, 34, [], 34⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12696645394 154618822656 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 11575 (mod 131072): B = 13654519570 (mod 154618822656), clock 34, endpoint 11404478 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨13654519570, 154618822656⟩, 34, [], 34⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13654519570 154618822656 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 12025 (mod 131072): B = 14185361170 (mod 154618822656), clock 34, endpoint 106630607 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨14185361170, 154618822656⟩, 34, [], 34⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14185361170 154618822656 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 13513 (mod 131072): B = 15940677394 (mod 154618822656), clock 34, endpoint 119825225 + 1162261467 z. -/
def route19 : Chain :=
  ⟨⟨15940677394, 154618822656⟩, 34, [], 34⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15940677394 154618822656 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 13874 (mod 131072): B = 16366530322 (mod 154618822656), clock 34, endpoint 41008781 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨16366530322, 154618822656⟩, 34, [], 34⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16366530322 154618822656 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 14514 (mod 131072): B = 17121505042 (mod 154618822656), clock 34, endpoint 42900482 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨17121505042, 154618822656⟩, 34, [], 34⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17121505042 154618822656 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 14835 (mod 131072): B = 17500172050 (mod 154618822656), clock 34, endpoint 43849289 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨17500172050, 154618822656⟩, 34, [], 34⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17500172050 154618822656 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 16306 (mod 131072): B = 19235434258 (mod 154618822656), clock 34, endpoint 16065749 + 129140163 z. -/
def route23 : Chain :=
  ⟨⟨19235434258, 154618822656⟩, 34, [], 34⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19235434258 154618822656 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 19257 (mod 131072): B = 22716575506 (mod 154618822656), clock 34, endpoint 56919764 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨22716575506, 154618822656⟩, 34, [], 34⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22716575506 154618822656 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 20585 (mod 131072): B = 24283148050 (mod 154618822656), clock 34, endpoint 20281682 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨24283148050, 154618822656⟩, 34, [], 34⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24283148050 154618822656 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 21481 (mod 131072): B = 25340112658 (mod 154618822656), clock 34, endpoint 63493427 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨25340112658, 154618822656⟩, 34, [], 34⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 25340112658 154618822656 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 22605 (mod 131072): B = 26666037010 (mod 154618822656), clock 34, endpoint 200447183 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨26666037010, 154618822656⟩, 34, [], 34⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26666037010 154618822656 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 23090 (mod 131072): B = 27238166290 (mod 154618822656), clock 34, endpoint 204747851 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨27238166290, 154618822656⟩, 34, [], 34⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27238166290 154618822656 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 23465 (mod 131072): B = 27680534290 (mod 154618822656), clock 34, endpoint 208073105 + 1162261467 z. -/
def route29 : Chain :=
  ⟨⟨27680534290, 154618822656⟩, 34, [], 34⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27680534290 154618822656 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 24233 (mod 131072): B = 28586503954 (mod 154618822656), clock 34, endpoint 71627744 + 387420489 z. -/
def route30 : Chain :=
  ⟨⟨28586503954, 154618822656⟩, 34, [], 34⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28586503954 154618822656 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 24811 (mod 131072): B = 29268340498 (mod 154618822656), clock 34, endpoint 73336187 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨29268340498, 154618822656⟩, 34, [], 34⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29268340498 154618822656 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 25219 (mod 131072): B = 29749636882 (mod 154618822656), clock 34, endpoint 223626440 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨29749636882, 154618822656⟩, 34, [], 34⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29749636882 154618822656 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 25458 (mod 131072): B = 30031572754 (mod 154618822656), clock 34, endpoint 75248579 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨30031572754, 154618822656⟩, 34, [], 34⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30031572754 154618822656 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 26790 (mod 131072): B = 31602863890 (mod 154618822656), clock 34, endpoint 79185683 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨31602863890, 154618822656⟩, 34, [], 34⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31602863890 154618822656 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 27197 (mod 131072): B = 32082980626 (mod 154618822656), clock 34, endpoint 241166060 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨32082980626, 154618822656⟩, 34, [], 34⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32082980626 154618822656 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 28009 (mod 131072): B = 33040854802 (mod 154618822656), clock 34, endpoint 248366351 + 1162261467 z. -/
def route36 : Chain :=
  ⟨⟨33040854802, 154618822656⟩, 34, [], 34⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33040854802 154618822656 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 28011 (mod 131072): B = 33043214098 (mod 154618822656), clock 34, endpoint 27598232 + 129140163 z. -/
def route37 : Chain :=
  ⟨⟨33043214098, 154618822656⟩, 34, [], 34⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33043214098 154618822656 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 28530 (mod 131072): B = 33655451410 (mod 154618822656), clock 34, endpoint 252986240 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨33655451410, 154618822656⟩, 34, [], 34⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33655451410 154618822656 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 29990 (mod 131072): B = 35377737490 (mod 154618822656), clock 34, endpoint 29548064 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨35377737490, 154618822656⟩, 34, [], 34⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35377737490 154618822656 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 31195 (mod 131072): B = 36799213330 (mod 154618822656), clock 34, endpoint 92205911 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨36799213330, 154618822656⟩, 34, [], 34⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36799213330 154618822656 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 32233 (mod 131072): B = 38023687954 (mod 154618822656), clock 34, endpoint 31758005 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨38023687954, 154618822656⟩, 34, [], 34⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38023687954 154618822656 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 32987 (mod 131072): B = 38913142546 (mod 154618822656), clock 34, endpoint 32500892 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨38913142546, 154618822656⟩, 34, [], 34⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38913142546 154618822656 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 33010 (mod 131072): B = 38940274450 (mod 154618822656), clock 34, endpoint 97570658 + 387420489 z. -/
def route43 : Chain :=
  ⟨⟨38940274450, 154618822656⟩, 34, [], 34⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38940274450 154618822656 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 33801 (mod 131072): B = 39873376018 (mod 154618822656), clock 34, endpoint 299726048 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨39873376018, 154618822656⟩, 34, [], 34⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39873376018 154618822656 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 35153 (mod 131072): B = 41468260114 (mod 154618822656), clock 34, endpoint 103904903 + 387420489 z. -/
def route45 : Chain :=
  ⟨⟨41468260114, 154618822656⟩, 34, [], 34⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41468260114 154618822656 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 36409 (mod 131072): B = 42949898002 (mod 154618822656), clock 34, endpoint 107617367 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨42949898002, 154618822656⟩, 34, [], 34⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42949898002 154618822656 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 36945 (mod 131072): B = 43582189330 (mod 154618822656), clock 34, endpoint 36400556 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨43582189330, 154618822656⟩, 34, [], 34⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43582189330 154618822656 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 37227 (mod 131072): B = 43914850066 (mod 154618822656), clock 34, endpoint 110035199 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨43914850066, 154618822656⟩, 34, [], 34⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43914850066 154618822656 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 37898 (mod 131072): B = 44706393874 (mod 154618822656), clock 34, endpoint 112018529 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨44706393874, 154618822656⟩, 34, [], 34⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44706393874 154618822656 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 39019 (mod 131072): B = 46028779282 (mod 154618822656), clock 34, endpoint 38443988 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨46028779282, 154618822656⟩, 34, [], 34⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46028779282 154618822656 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 39206 (mod 131072): B = 46249373458 (mod 154618822656), clock 34, endpoint 115884695 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨46249373458, 154618822656⟩, 34, [], 34⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46249373458 154618822656 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 39287 (mod 131072): B = 46344924946 (mod 154618822656), clock 34, endpoint 116124113 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨46344924946, 154618822656⟩, 34, [], 34⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46344924946 154618822656 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 39603 (mod 131072): B = 46717693714 (mod 154618822656), clock 34, endpoint 117058142 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨46717693714, 154618822656⟩, 34, [], 34⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46717693714 154618822656 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 40021 (mod 131072): B = 47210786578 (mod 154618822656), clock 34, endpoint 354880973 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨47210786578, 154618822656⟩, 34, [], 34⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47210786578 154618822656 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 40201 (mod 131072): B = 47423123218 (mod 154618822656), clock 34, endpoint 356477096 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨47423123218, 154618822656⟩, 34, [], 34⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47423123218 154618822656 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 40450 (mod 131072): B = 47716855570 (mod 154618822656), clock 34, endpoint 119561690 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨47716855570, 154618822656⟩, 34, [], 34⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47716855570 154618822656 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 40627 (mod 131072): B = 47925653266 (mod 154618822656), clock 34, endpoint 13342763 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨47925653266, 154618822656⟩, 34, [], 34⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47925653266 154618822656 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 40895 (mod 131072): B = 48241798930 (mod 154618822656), clock 34, endpoint 120877013 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨48241798930, 154618822656⟩, 34, [], 34⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48241798930 154618822656 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 41225 (mod 131072): B = 48631082770 (mod 154618822656), clock 34, endpoint 1096671791 + 3486784401 z. -/
def route59 : Chain :=
  ⟨⟨48631082770, 154618822656⟩, 34, [], 34⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48631082770 154618822656 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 41919 (mod 131072): B = 49449758482 (mod 154618822656), clock 34, endpoint 371711207 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨49449758482, 154618822656⟩, 34, [], 34⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49449758482 154618822656 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 42203 (mod 131072): B = 49784778514 (mod 154618822656), clock 34, endpoint 124743179 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨49784778514, 154618822656⟩, 34, [], 34⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49784778514 154618822656 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 47115 (mod 131072): B = 55579209490 (mod 154618822656), clock 34, endpoint 139261988 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨55579209490, 154618822656⟩, 34, [], 34⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55579209490 154618822656 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 47593 (mod 131072): B = 56143081234 (mod 154618822656), clock 34, endpoint 140674853 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨56143081234, 154618822656⟩, 34, [], 34⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56143081234 154618822656 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 47883 (mod 131072): B = 56485179154 (mod 154618822656), clock 34, endpoint 424596089 + 1162261467 z. -/
def route64 : Chain :=
  ⟨⟨56485179154, 154618822656⟩, 34, [], 34⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56485179154 154618822656 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 50307 (mod 131072): B = 59344645906 (mod 154618822656), clock 34, endpoint 148696850 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨59344645906, 154618822656⟩, 34, [], 34⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59344645906 154618822656 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 51628 (mod 131072): B = 60902960914 (mod 154618822656), clock 34, endpoint 50867147 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨60902960914, 154618822656⟩, 34, [], 34⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60902960914 154618822656 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 52095 (mod 131072): B = 61453856530 (mod 154618822656), clock 34, endpoint 153981791 + 387420489 z. -/
def route67 : Chain :=
  ⟨⟨61453856530, 154618822656⟩, 34, [], 34⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61453856530 154618822656 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 52821 (mod 131072): B = 62310280978 (mod 154618822656), clock 34, endpoint 468383069 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨62310280978, 154618822656⟩, 34, [], 34⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62310280978 154618822656 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 52914 (mod 131072): B = 62419988242 (mod 154618822656), clock 34, endpoint 156402578 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨62419988242, 154618822656⟩, 34, [], 34⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62419988242 154618822656 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 53561 (mod 131072): B = 63183220498 (mod 154618822656), clock 34, endpoint 158314970 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨63183220498, 154618822656⟩, 34, [], 34⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63183220498 154618822656 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 55283 (mod 131072): B = 65214574354 (mod 154618822656), clock 34, endpoint 163404830 + 387420489 z. -/
def route71 : Chain :=
  ⟨⟨65214574354, 154618822656⟩, 34, [], 34⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65214574354 154618822656 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 56114 (mod 131072): B = 66194861842 (mod 154618822656), clock 34, endpoint 55287029 + 129140163 z. -/
def route72 : Chain :=
  ⟨⟨66194861842, 154618822656⟩, 34, [], 34⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66194861842 154618822656 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 57067 (mod 131072): B = 67319066386 (mod 154618822656), clock 34, endpoint 168677948 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨67319066386, 154618822656⟩, 34, [], 34⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67319066386 154618822656 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 58091 (mod 131072): B = 68527025938 (mod 154618822656), clock 34, endpoint 515114012 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨68527025938, 154618822656⟩, 34, [], 34⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68527025938 154618822656 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 58537 (mod 131072): B = 69053148946 (mod 154618822656), clock 34, endpoint 173022950 + 387420489 z. -/
def route75 : Chain :=
  ⟨⟨69053148946, 154618822656⟩, 34, [], 34⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69053148946 154618822656 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 58547 (mod 131072): B = 69064945426 (mod 154618822656), clock 34, endpoint 57684170 + 129140163 z. -/
def route76 : Chain :=
  ⟨⟨69064945426, 154618822656⟩, 34, [], 34⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69064945426 154618822656 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 61035 (mod 131072): B = 71999909650 (mod 154618822656), clock 34, endpoint 60135500 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨71999909650, 154618822656⟩, 34, [], 34⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71999909650 154618822656 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 61993 (mod 131072): B = 73130012434 (mod 154618822656), clock 34, endpoint 183238139 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨73130012434, 154618822656⟩, 34, [], 34⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73130012434 154618822656 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 62371 (mod 131072): B = 73575919378 (mod 154618822656), clock 34, endpoint 553066274 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨73575919378, 154618822656⟩, 34, [], 34⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73575919378 154618822656 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 62839 (mod 131072): B = 74127994642 (mod 154618822656), clock 34, endpoint 185738732 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨74127994642, 154618822656⟩, 34, [], 34⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74127994642 154618822656 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 63037 (mod 131072): B = 74361564946 (mod 154618822656), clock 34, endpoint 558971930 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨74361564946, 154618822656⟩, 34, [], 34⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74361564946 154618822656 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 63573 (mod 131072): B = 74993856274 (mod 154618822656), clock 34, endpoint 563724830 + 1162261467 z. -/
def route82 : Chain :=
  ⟨⟨74993856274, 154618822656⟩, 34, [], 34⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74993856274 154618822656 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 63657 (mod 131072): B = 75092946706 (mod 154618822656), clock 34, endpoint 564469688 + 1162261467 z. -/
def route83 : Chain :=
  ⟨⟨75092946706, 154618822656⟩, 34, [], 34⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75092946706 154618822656 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 64077 (mod 131072): B = 75588398866 (mod 154618822656), clock 34, endpoint 568193975 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨75588398866, 154618822656⟩, 34, [], 34⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75588398866 154618822656 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 64789 (mod 131072): B = 76428308242 (mod 154618822656), clock 34, endpoint 574507529 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨76428308242, 154618822656⟩, 34, [], 34⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76428308242 154618822656 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 65330 (mod 131072): B = 77066497810 (mod 154618822656), clock 34, endpoint 193101590 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨77066497810, 154618822656⟩, 34, [], 34⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77066497810 154618822656 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 65385 (mod 131072): B = 77131378450 (mod 154618822656), clock 34, endpoint 1739377415 + 3486784401 z. -/
def route87 : Chain :=
  ⟨⟨77131378450, 154618822656⟩, 34, [], 34⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77131378450 154618822656 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 66839 (mod 131072): B = 78846586642 (mod 154618822656), clock 34, endpoint 65853956 + 129140163 z. -/
def route88 : Chain :=
  ⟨⟨78846586642, 154618822656⟩, 34, [], 34⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78846586642 154618822656 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 66981 (mod 131072): B = 79014096658 (mod 154618822656), clock 34, endpoint 197981588 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨79014096658, 154618822656⟩, 34, [], 34⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79014096658 154618822656 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 67122 (mod 131072): B = 79180427026 (mod 154618822656), clock 34, endpoint 66132785 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨79180427026, 154618822656⟩, 34, [], 34⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79180427026 154618822656 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 68083 (mod 131072): B = 80314068754 (mod 154618822656), clock 34, endpoint 67079621 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨80314068754, 154618822656⟩, 34, [], 34⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80314068754 154618822656 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 72041 (mod 131072): B = 84983115538 (mod 154618822656), clock 34, endpoint 70979285 + 129140163 z. -/
def route92 : Chain :=
  ⟨⟨84983115538, 154618822656⟩, 34, [], 34⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84983115538 154618822656 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 72221 (mod 131072): B = 85195452178 (mod 154618822656), clock 34, endpoint 213469895 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨85195452178, 154618822656⟩, 34, [], 34⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85195452178 154618822656 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 73465 (mod 131072): B = 86662934290 (mod 154618822656), clock 34, endpoint 217146890 + 387420489 z. -/
def route94 : Chain :=
  ⟨⟨86662934290, 154618822656⟩, 34, [], 34⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86662934290 154618822656 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 73553 (mod 131072): B = 86766743314 (mod 154618822656), clock 34, endpoint 217406999 + 387420489 z. -/
def route95 : Chain :=
  ⟨⟨86766743314, 154618822656⟩, 34, [], 34⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86766743314 154618822656 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 73961 (mod 131072): B = 87248039698 (mod 154618822656), clock 34, endpoint 655838876 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨87248039698, 154618822656⟩, 34, [], 34⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87248039698 154618822656 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 74667 (mod 131072): B = 88080871186 (mod 154618822656), clock 34, endpoint 24522194 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨88080871186, 154618822656⟩, 34, [], 34⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88080871186 154618822656 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 75273 (mod 131072): B = 88795737874 (mod 154618822656), clock 34, endpoint 667472840 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨88795737874, 154618822656⟩, 34, [], 34⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88795737874 154618822656 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 75547 (mod 131072): B = 89118961426 (mod 154618822656), clock 34, endpoint 74433611 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨89118961426, 154618822656⟩, 34, [], 34⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89118961426 154618822656 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 77525 (mod 131072): B = 91452305170 (mod 154618822656), clock 34, endpoint 687442115 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨91452305170, 154618822656⟩, 34, [], 34⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91452305170 154618822656 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 77675 (mod 131072): B = 91629252370 (mod 154618822656), clock 34, endpoint 229590740 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨91629252370, 154618822656⟩, 34, [], 34⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91629252370 154618822656 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 79427 (mod 131072): B = 93695995666 (mod 154618822656), clock 34, endpoint 704307818 + 1162261467 z. -/
def route102 : Chain :=
  ⟨⟨93695995666, 154618822656⟩, 34, [], 34⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93695995666 154618822656 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 79654 (mod 131072): B = 93963775762 (mod 154618822656), clock 34, endpoint 235440236 + 387420489 z. -/
def route103 : Chain :=
  ⟨⟨93963775762, 154618822656⟩, 34, [], 34⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93963775762 154618822656 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 81419 (mod 131072): B = 96045854482 (mod 154618822656), clock 34, endpoint 240657194 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨96045854482, 154618822656⟩, 34, [], 34⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96045854482 154618822656 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 81897 (mod 131072): B = 96609726226 (mod 154618822656), clock 34, endpoint 242070059 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨96609726226, 154618822656⟩, 34, [], 34⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96609726226 154618822656 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 82598 (mod 131072): B = 97436659474 (mod 154618822656), clock 34, endpoint 244142063 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨97436659474, 154618822656⟩, 34, [], 34⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97436659474 154618822656 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 82651 (mod 131072): B = 97499180818 (mod 154618822656), clock 34, endpoint 244298720 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨97499180818, 154618822656⟩, 34, [], 34⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97499180818 154618822656 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 82751 (mod 131072): B = 97617145618 (mod 154618822656), clock 34, endpoint 244594298 + 387420489 z. -/
def route108 : Chain :=
  ⟨⟨97617145618, 154618822656⟩, 34, [], 34⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97617145618 154618822656 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 83731 (mod 131072): B = 98773200658 (mod 154618822656), clock 34, endpoint 247490966 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨98773200658, 154618822656⟩, 34, [], 34⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98773200658 154618822656 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 83930 (mod 131072): B = 99007950610 (mod 154618822656), clock 34, endpoint 248079167 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨99007950610, 154618822656⟩, 34, [], 34⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99007950610 154618822656 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 84198 (mod 131072): B = 99324096274 (mod 154618822656), clock 34, endpoint 82957106 + 129140163 z. -/
def route111 : Chain :=
  ⟨⟨99324096274, 154618822656⟩, 34, [], 34⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99324096274 154618822656 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 85170 (mod 131072): B = 100470714130 (mod 154618822656), clock 34, endpoint 251744339 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨100470714130, 154618822656⟩, 34, [], 34⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100470714130 154618822656 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 85442 (mod 131072): B = 100791578386 (mod 154618822656), clock 34, endpoint 84182771 + 129140163 z. -/
def route113 : Chain :=
  ⟨⟨100791578386, 154618822656⟩, 34, [], 34⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100791578386 154618822656 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 85641 (mod 131072): B = 101026328338 (mod 154618822656), clock 34, endpoint 253136513 + 387420489 z. -/
def route114 : Chain :=
  ⟨⟨101026328338, 154618822656⟩, 34, [], 34⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101026328338 154618822656 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 86194 (mod 131072): B = 101678673682 (mod 154618822656), clock 34, endpoint 764313185 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨101678673682, 154618822656⟩, 34, [], 34⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101678673682 154618822656 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 86659 (mod 131072): B = 102227210002 (mod 154618822656), clock 34, endpoint 256145501 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨102227210002, 154618822656⟩, 34, [], 34⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102227210002 154618822656 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 86707 (mod 131072): B = 102283833106 (mod 154618822656), clock 34, endpoint 85429127 + 129140163 z. -/
def route117 : Chain :=
  ⟨⟨102283833106, 154618822656⟩, 34, [], 34⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 102283833106 154618822656 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 87401 (mod 131072): B = 103102508818 (mod 154618822656), clock 34, endpoint 258338693 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨103102508818, 154618822656⟩, 34, [], 34⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103102508818 154618822656 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 88889 (mod 131072): B = 104857825042 (mod 154618822656), clock 34, endpoint 788210696 + 1162261467 z. -/
def route119 : Chain :=
  ⟨⟨104857825042, 154618822656⟩, 34, [], 34⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104857825042 154618822656 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 89138 (mod 131072): B = 105151557394 (mod 154618822656), clock 34, endpoint 87824297 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨105151557394, 154618822656⟩, 34, [], 34⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105151557394 154618822656 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 89193 (mod 131072): B = 105216438034 (mod 154618822656), clock 34, endpoint 87878486 + 129140163 z. -/
def route121 : Chain :=
  ⟨⟨105216438034, 154618822656⟩, 34, [], 34⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105216438034 154618822656 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 90150 (mod 131072): B = 106345361170 (mod 154618822656), clock 34, endpoint 266464142 + 387420489 z. -/
def route122 : Chain :=
  ⟨⟨106345361170, 154618822656⟩, 34, [], 34⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106345361170 154618822656 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 90475 (mod 131072): B = 106728746770 (mod 154618822656), clock 34, endpoint 89141591 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨106728746770, 154618822656⟩, 34, [], 34⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 106728746770 154618822656 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 90761 (mod 131072): B = 107066126098 (mod 154618822656), clock 34, endpoint 804810377 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨107066126098, 154618822656⟩, 34, [], 34⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107066126098 154618822656 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 92083 (mod 131072): B = 108625620754 (mod 154618822656), clock 34, endpoint 30241964 + 43046721 z. -/
def route125 : Chain :=
  ⟨⟨108625620754, 154618822656⟩, 34, [], 34⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108625620754 154618822656 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 92454 (mod 131072): B = 109063270162 (mod 154618822656), clock 34, endpoint 91091423 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨109063270162, 154618822656⟩, 34, [], 34⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109063270162 154618822656 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 93698 (mod 131072): B = 110530752274 (mod 154618822656), clock 34, endpoint 92317088 + 129140163 z. -/
def route127 : Chain :=
  ⟨⟨110530752274, 154618822656⟩, 34, [], 34⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110530752274 154618822656 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 93865 (mod 131072): B = 110727753490 (mod 154618822656), clock 34, endpoint 832334636 + 1162261467 z. -/
def route128 : Chain :=
  ⟨⟨110727753490, 154618822656⟩, 34, [], 34⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110727753490 154618822656 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 95451 (mod 131072): B = 112598675218 (mod 154618822656), clock 34, endpoint 94044251 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨112598675218, 154618822656⟩, 34, [], 34⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112598675218 154618822656 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 95843 (mod 131072): B = 113061097234 (mod 154618822656), clock 34, endpoint 849874256 + 1162261467 z. -/
def route130 : Chain :=
  ⟨⟨113061097234, 154618822656⟩, 34, [], 34⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113061097234 154618822656 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 96561 (mod 131072): B = 113908084498 (mod 154618822656), clock 34, endpoint 285413672 + 387420489 z. -/
def route131 : Chain :=
  ⟨⟨113908084498, 154618822656⟩, 34, [], 34⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113908084498 154618822656 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 96937 (mod 131072): B = 114351632146 (mod 154618822656), clock 34, endpoint 2578725416 + 3486784401 z. -/
def route132 : Chain :=
  ⟨⟨114351632146, 154618822656⟩, 34, [], 34⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114351632146 154618822656 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 97905 (mod 131072): B = 115493531410 (mod 154618822656), clock 34, endpoint 289386245 + 387420489 z. -/
def route133 : Chain :=
  ⟨⟨115493531410, 154618822656⟩, 34, [], 34⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115493531410 154618822656 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 97993 (mod 131072): B = 115597340434 (mod 154618822656), clock 34, endpoint 289646354 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨115597340434, 154618822656⟩, 34, [], 34⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115597340434 154618822656 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 98409 (mod 131072): B = 116088074002 (mod 154618822656), clock 34, endpoint 290875961 + 387420489 z. -/
def route135 : Chain :=
  ⟨⟨116088074002, 154618822656⟩, 34, [], 34⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116088074002 154618822656 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 98835 (mod 131072): B = 116590604050 (mod 154618822656), clock 34, endpoint 292135124 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨116590604050, 154618822656⟩, 34, [], 34⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116590604050 154618822656 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 99635 (mod 131072): B = 117534322450 (mod 154618822656), clock 34, endpoint 98166584 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨117534322450, 154618822656⟩, 34, [], 34⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117534322450 154618822656 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 99917 (mod 131072): B = 117866983186 (mod 154618822656), clock 34, endpoint 885999845 + 1162261467 z. -/
def route138 : Chain :=
  ⟨⟨117866983186, 154618822656⟩, 34, [], 34⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117866983186 154618822656 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 101311 (mod 131072): B = 119511412498 (mod 154618822656), clock 34, endpoint 299453645 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨119511412498, 154618822656⟩, 34, [], 34⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119511412498 154618822656 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 101804 (mod 131072): B = 120092978962 (mod 154618822656), clock 34, endpoint 100303616 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨120092978962, 154618822656⟩, 34, [], 34⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120092978962 154618822656 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 101851 (mod 131072): B = 120148422418 (mod 154618822656), clock 34, endpoint 301049768 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨120148422418, 154618822656⟩, 34, [], 34⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120148422418 154618822656 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 102875 (mod 131072): B = 121356381970 (mod 154618822656), clock 34, endpoint 912229472 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨121356381970, 154618822656⟩, 34, [], 34⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121356381970 154618822656 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 103103 (mod 131072): B = 121625341714 (mod 154618822656), clock 34, endpoint 101583470 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨121625341714, 154618822656⟩, 34, [], 34⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121625341714 154618822656 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 103113 (mod 131072): B = 121637138194 (mod 154618822656), clock 34, endpoint 914339900 + 1162261467 z. -/
def route144 : Chain :=
  ⟨⟨121637138194, 154618822656⟩, 34, [], 34⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121637138194 154618822656 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 103811 (mod 131072): B = 122460532498 (mod 154618822656), clock 34, endpoint 306843104 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨122460532498, 154618822656⟩, 34, [], 34⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122460532498 154618822656 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 105778 (mod 131072): B = 124780900114 (mod 154618822656), clock 34, endpoint 312657131 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨124780900114, 154618822656⟩, 34, [], 34⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124780900114 154618822656 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 105809 (mod 131072): B = 124817469202 (mod 154618822656), clock 34, endpoint 312748760 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨124817469202, 154618822656⟩, 34, [], 34⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124817469202 154618822656 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 105842 (mod 131072): B = 124856397586 (mod 154618822656), clock 34, endpoint 938538902 + 1162261467 z. -/
def route148 : Chain :=
  ⟨⟨124856397586, 154618822656⟩, 34, [], 34⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124856397586 154618822656 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 106833 (mod 131072): B = 126025428754 (mod 154618822656), clock 34, endpoint 947326448 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨126025428754, 154618822656⟩, 34, [], 34⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126025428754 154618822656 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 106835 (mod 131072): B = 126027788050 (mod 154618822656), clock 34, endpoint 105260465 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨126027788050, 154618822656⟩, 34, [], 34⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126027788050 154618822656 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 107099 (mod 131072): B = 126339215122 (mod 154618822656), clock 34, endpoint 105520574 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨126339215122, 154618822656⟩, 34, [], 34⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126339215122 154618822656 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 107530 (mod 131072): B = 126847643410 (mod 154618822656), clock 34, endpoint 953506991 + 1162261467 z. -/
def route152 : Chain :=
  ⟨⟨126847643410, 154618822656⟩, 34, [], 34⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126847643410 154618822656 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 107605 (mod 131072): B = 126936117010 (mod 154618822656), clock 34, endpoint 2862516125 + 3486784401 z. -/
def route153 : Chain :=
  ⟨⟨126936117010, 154618822656⟩, 34, [], 34⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126936117010 154618822656 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 107945 (mod 131072): B = 127337197330 (mod 154618822656), clock 34, endpoint 319062314 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨127337197330, 154618822656⟩, 34, [], 34⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127337197330 154618822656 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 107991 (mod 131072): B = 127391461138 (mod 154618822656), clock 34, endpoint 11822159 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨127391461138, 154618822656⟩, 34, [], 34⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127391461138 154618822656 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 110997 (mod 131072): B = 130937483026 (mod 154618822656), clock 34, endpoint 984250097 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨130937483026, 154618822656⟩, 34, [], 34⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130937483026 154618822656 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 111113 (mod 131072): B = 131074322194 (mod 154618822656), clock 34, endpoint 985278710 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨131074322194, 154618822656⟩, 34, [], 34⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131074322194 154618822656 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 111501 (mod 131072): B = 131532025618 (mod 154618822656), clock 34, endpoint 329573081 + 387420489 z. -/
def route158 : Chain :=
  ⟨⟨131532025618, 154618822656⟩, 34, [], 34⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131532025618 154618822656 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 112978 (mod 131072): B = 133274365714 (mod 154618822656), clock 34, endpoint 333938774 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨133274365714, 154618822656⟩, 34, [], 34⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133274365714 154618822656 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 112981 (mod 131072): B = 133277904658 (mod 154618822656), clock 34, endpoint 1001842922 + 1162261467 z. -/
def route160 : Chain :=
  ⟨⟨133277904658, 154618822656⟩, 34, [], 34⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133277904658 154618822656 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 113065 (mod 131072): B = 133376995090 (mod 154618822656), clock 34, endpoint 1002587780 + 1162261467 z. -/
def route161 : Chain :=
  ⟨⟨133376995090, 154618822656⟩, 34, [], 34⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133376995090 154618822656 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 113485 (mod 131072): B = 133872447250 (mod 154618822656), clock 34, endpoint 1006312067 + 1162261467 z. -/
def route162 : Chain :=
  ⟨⟨133872447250, 154618822656⟩, 34, [], 34⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133872447250 154618822656 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 113977 (mod 131072): B = 134452834066 (mod 154618822656), clock 34, endpoint 336891602 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨134452834066, 154618822656⟩, 34, [], 34⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134452834066 154618822656 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 114995 (mod 131072): B = 135653715730 (mod 154618822656), clock 34, endpoint 339900590 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨135653715730, 154618822656⟩, 34, [], 34⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135653715730 154618822656 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 116033 (mod 131072): B = 136878190354 (mod 154618822656), clock 34, endpoint 114322898 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨136878190354, 154618822656⟩, 34, [], 34⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136878190354 154618822656 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 116747 (mod 131072): B = 137720459026 (mod 154618822656), clock 34, endpoint 1035237368 + 1162261467 z. -/
def route166 : Chain :=
  ⟨⟨137720459026, 154618822656⟩, 34, [], 34⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137720459026 154618822656 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 116843 (mod 131072): B = 137833705234 (mod 154618822656), clock 34, endpoint 345362879 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨137833705234, 154618822656⟩, 34, [], 34⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137833705234 154618822656 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 117483 (mod 131072): B = 138588679954 (mod 154618822656), clock 34, endpoint 347254580 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨138588679954, 154618822656⟩, 34, [], 34⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138588679954 154618822656 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 118578 (mod 131072): B = 139880394514 (mod 154618822656), clock 34, endpoint 116830388 + 129140163 z. -/
def route169 : Chain :=
  ⟨⟨139880394514, 154618822656⟩, 34, [], 34⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139880394514 154618822656 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 119273 (mod 131072): B = 140700249874 (mod 154618822656), clock 34, endpoint 1057636298 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨140700249874, 154618822656⟩, 34, [], 34⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140700249874 154618822656 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 119275 (mod 131072): B = 140702609170 (mod 154618822656), clock 34, endpoint 117517115 + 129140163 z. -/
def route171 : Chain :=
  ⟨⟨140702609170, 154618822656⟩, 34, [], 34⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140702609170 154618822656 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 120274 (mod 131072): B = 141881077522 (mod 154618822656), clock 34, endpoint 118501391 + 129140163 z. -/
def route172 : Chain :=
  ⟨⟨141881077522, 154618822656⟩, 34, [], 34⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141881077522 154618822656 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 120963 (mod 131072): B = 142693854994 (mod 154618822656), clock 34, endpoint 357540707 + 387420489 z. -/
def route173 : Chain :=
  ⟨⟨142693854994, 154618822656⟩, 34, [], 34⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142693854994 154618822656 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 122445 (mod 131072): B = 144442093330 (mod 154618822656), clock 34, endpoint 3257290604 + 3486784401 z. -/
def route174 : Chain :=
  ⟨⟨144442093330, 154618822656⟩, 34, [], 34⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144442093330 154618822656 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 122459 (mod 131072): B = 144458608402 (mod 154618822656), clock 34, endpoint 361962560 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨144458608402, 154618822656⟩, 34, [], 34⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144458608402 154618822656 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 126059 (mod 131072): B = 148705341202 (mod 154618822656), clock 34, endpoint 1117810145 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨148705341202, 154618822656⟩, 34, [], 34⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148705341202 154618822656 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 129629 (mod 131072): B = 152916684562 (mod 154618822656), clock 34, endpoint 42572837 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨152916684562, 154618822656⟩, 34, [], 34⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 152916684562 154618822656 :=
  path (face J) hinv route177 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow11Depth17
