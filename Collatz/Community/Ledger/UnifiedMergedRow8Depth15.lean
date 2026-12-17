import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) depth 15: 127 merged classes

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15, none of them a subclass
of vadymshvydun's landed largest row-8 class `n = 0 (mod 4)`:
n = 139, 391, 421, 647, 733, 1093, 1253, 1430, 1514, 1582, 1650, 2202, 2366, 3063, 3070, 3290, 3770, 4181, 4266, 5114, 5298, 5614, 5989, 6066, 6218, 6245, 6350, 6682, 6909, 6915, 7038, 7115, 7223, 7685, 7858, 8074, 8661, 8818, 8901, 9114, 9130, 9157, 9403, 9603, 10202, 10423, 10458, 10955, 11093, 11102, 12167, 12174, 13283, 13335, 13443, 13511, 13595, 13637, 13821, 13891, 14077, 14334, 14642, 14909, 15086, 15306, 15587, 16198, 16282, 16779, 17015, 17547, 17582, 17598, 17765, 18261, 18366, 19109, 19259, 19293, 19319, 19506, 20061, 20423, 20677, 20942, 20997, 21853, 22019, 22218, 22474, 22662, 22683, 23306, 23821, 23994, 24762, 25435, 25879, 25885, 26021, 26350, 26366, 26595, 26811, 26970, 27406, 27575, 27591, 27690, 28423, 28458, 28637, 28875, 29278, 29630, 29879, 30250, 30327, 30589, 31323, 31363, 31790, 32099, 32445, 32558, 32570 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 29, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 127/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 139 (mod 32768): B = 20516626 (mod 4831838208), clock 29, endpoint 1645040 + 387420489 z. -/
def route0 : Chain :=
  ⟨⟨20516626, 4831838208⟩, 29, [], 29⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20516626 4831838208 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 391 (mod 32768): B = 57675538 (mod 4831838208), clock 29, endpoint 4624472 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨57675538, 4831838208⟩, 29, [], 29⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57675538 4831838208 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 421 (mod 32768): B = 62099218 (mod 4831838208), clock 29, endpoint 553241 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨62099218, 4831838208⟩, 29, [], 29⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62099218 4831838208 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 647 (mod 32768): B = 95424274 (mod 4831838208), clock 29, endpoint 850133 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨95424274, 4831838208⟩, 29, [], 29⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95424274 4831838208 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 733 (mod 32768): B = 108105490 (mod 4831838208), clock 29, endpoint 963110 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨108105490, 4831838208⟩, 29, [], 29⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108105490 4831838208 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 1093 (mod 32768): B = 161189650 (mod 4831838208), clock 29, endpoint 4308104 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨161189650, 4831838208⟩, 29, [], 29⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161189650 4831838208 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 1253 (mod 32768): B = 184782610 (mod 4831838208), clock 29, endpoint 44448041 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨184782610, 4831838208⟩, 29, [], 29⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 184782610 4831838208 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 1430 (mod 32768): B = 210882322 (mod 4831838208), clock 29, endpoint 626249 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨210882322, 4831838208⟩, 29, [], 29⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 210882322 4831838208 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 1514 (mod 32768): B = 223268626 (mod 4831838208), clock 29, endpoint 663032 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨223268626, 4831838208⟩, 29, [], 29⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223268626 4831838208 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1582 (mod 32768): B = 233295634 (mod 4831838208), clock 29, endpoint 2078426 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨233295634, 4831838208⟩, 29, [], 29⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233295634 4831838208 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1650 (mod 32768): B = 243322642 (mod 4831838208), clock 29, endpoint 6503267 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨243322642, 4831838208⟩, 29, [], 29⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243322642 4831838208 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 2202 (mod 32768): B = 324718354 (mod 4831838208), clock 29, endpoint 2892908 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨324718354, 4831838208⟩, 29, [], 29⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 324718354 4831838208 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 2366 (mod 32768): B = 348901138 (mod 4831838208), clock 29, endpoint 1036118 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨348901138, 4831838208⟩, 29, [], 29⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 348901138 4831838208 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3063 (mod 32768): B = 451677970 (mod 4831838208), clock 29, endpoint 12071963 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨451677970, 4831838208⟩, 29, [], 29⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 451677970 4831838208 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3070 (mod 32768): B = 452710162 (mod 4831838208), clock 29, endpoint 1344395 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨452710162, 4831838208⟩, 29, [], 29⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 452710162 4831838208 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3290 (mod 32768): B = 485150482 (mod 4831838208), clock 29, endpoint 12966581 + 129140163 z. -/
def route15 : Chain :=
  ⟨⟨485150482, 4831838208⟩, 29, [], 29⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 485150482 4831838208 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3770 (mod 32768): B = 555929362 (mod 4831838208), clock 29, endpoint 14858282 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨555929362, 4831838208⟩, 29, [], 29⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 555929362 4831838208 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4181 (mod 32768): B = 616533778 (mod 4831838208), clock 29, endpoint 5492684 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨616533778, 4831838208⟩, 29, [], 29⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 616533778 4831838208 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4266 (mod 32768): B = 629067538 (mod 4831838208), clock 29, endpoint 5604347 + 43046721 z. -/
def route18 : Chain :=
  ⟨⟨629067538, 4831838208⟩, 29, [], 29⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 629067538 4831838208 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5114 (mod 32768): B = 754110226 (mod 4831838208), clock 29, endpoint 6718349 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨754110226, 4831838208⟩, 29, [], 29⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 754110226 4831838208 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5298 (mod 32768): B = 781242130 (mod 4831838208), clock 29, endpoint 20880200 + 129140163 z. -/
def route20 : Chain :=
  ⟨⟨781242130, 4831838208⟩, 29, [], 29⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 781242130 4831838208 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5614 (mod 32768): B = 827838226 (mod 4831838208), clock 29, endpoint 2458397 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨827838226, 4831838208⟩, 29, [], 29⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 827838226 4831838208 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5989 (mod 32768): B = 883134226 (mod 4831838208), clock 29, endpoint 70810382 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨883134226, 4831838208⟩, 29, [], 29⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 883134226 4831838208 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6066 (mod 32768): B = 894488338 (mod 4831838208), clock 29, endpoint 2656325 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨894488338, 4831838208⟩, 29, [], 29⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 894488338 4831838208 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6218 (mod 32768): B = 916901650 (mod 4831838208), clock 29, endpoint 8168654 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨916901650, 4831838208⟩, 29, [], 29⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 916901650 4831838208 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6245 (mod 32768): B = 920882962 (mod 4831838208), clock 29, endpoint 8204123 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨920882962, 4831838208⟩, 29, [], 29⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 920882962 4831838208 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6350 (mod 32768): B = 936365842 (mod 4831838208), clock 29, endpoint 2780687 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨936365842, 4831838208⟩, 29, [], 29⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 936365842 4831838208 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6682 (mod 32768): B = 985321234 (mod 4831838208), clock 29, endpoint 26334605 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨985321234, 4831838208⟩, 29, [], 29⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 985321234 4831838208 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6909 (mod 32768): B = 1018793746 (mod 4831838208), clock 29, endpoint 27229223 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨1018793746, 4831838208⟩, 29, [], 29⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1018793746 4831838208 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6915 (mod 32768): B = 1019678482 (mod 4831838208), clock 29, endpoint 81758603 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨1019678482, 4831838208⟩, 29, [], 29⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1019678482 4831838208 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 7038 (mod 32768): B = 1037815570 (mod 4831838208), clock 29, endpoint 9245873 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨1037815570, 4831838208⟩, 29, [], 29⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1037815570 4831838208 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7115 (mod 32768): B = 1049169682 (mod 4831838208), clock 29, endpoint 28041077 + 129140163 z. -/
def route31 : Chain :=
  ⟨⟨1049169682, 4831838208⟩, 29, [], 29⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1049169682 4831838208 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7223 (mod 32768): B = 1065094930 (mod 4831838208), clock 29, endpoint 85400129 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨1065094930, 4831838208⟩, 29, [], 29⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1065094930 4831838208 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7685 (mod 32768): B = 1133219602 (mod 4831838208), clock 29, endpoint 90862418 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨1133219602, 4831838208⟩, 29, [], 29⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1133219602 4831838208 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7858 (mod 32768): B = 1158729490 (mod 4831838208), clock 29, endpoint 10323092 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨1158729490, 4831838208⟩, 29, [], 29⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1158729490 4831838208 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 8074 (mod 32768): B = 1190579986 (mod 4831838208), clock 29, endpoint 3535616 + 14348907 z. -/
def route35 : Chain :=
  ⟨⟨1190579986, 4831838208⟩, 29, [], 29⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1190579986 4831838208 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 8661 (mod 32768): B = 1277136658 (mod 4831838208), clock 29, endpoint 34133933 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨1277136658, 4831838208⟩, 29, [], 29⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1277136658 4831838208 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 8818 (mod 32768): B = 1300287250 (mod 4831838208), clock 29, endpoint 11584226 + 43046721 z. -/
def route37 : Chain :=
  ⟨⟨1300287250, 4831838208⟩, 29, [], 29⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1300287250 4831838208 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8901 (mod 32768): B = 1312526098 (mod 4831838208), clock 29, endpoint 105239351 + 387420489 z. -/
def route38 : Chain :=
  ⟨⟨1312526098, 4831838208⟩, 29, [], 29⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1312526098 4831838208 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 9114 (mod 32768): B = 1343934226 (mod 4831838208), clock 29, endpoint 35919227 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨1343934226, 4831838208⟩, 29, [], 29⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1343934226 4831838208 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 9130 (mod 32768): B = 1346293522 (mod 4831838208), clock 29, endpoint 11994095 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨1346293522, 4831838208⟩, 29, [], 29⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1346293522 4831838208 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 9157 (mod 32768): B = 1350274834 (mod 4831838208), clock 29, endpoint 12029564 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨1350274834, 4831838208⟩, 29, [], 29⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1350274834 4831838208 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 9403 (mod 32768): B = 1386549010 (mod 4831838208), clock 29, endpoint 111174563 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨1386549010, 4831838208⟩, 29, [], 29⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1386549010 4831838208 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9603 (mod 32768): B = 1416040210 (mod 4831838208), clock 29, endpoint 37846397 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨1416040210, 4831838208⟩, 29, [], 29⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1416040210 4831838208 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 10202 (mod 32768): B = 1504366354 (mod 4831838208), clock 29, endpoint 120621251 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨1504366354, 4831838208⟩, 29, [], 29⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1504366354 4831838208 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 10423 (mod 32768): B = 1536954130 (mod 4831838208), clock 29, endpoint 41078054 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨1536954130, 4831838208⟩, 29, [], 29⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1536954130 4831838208 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 10458 (mod 32768): B = 1542115090 (mod 4831838208), clock 29, endpoint 13738664 + 43046721 z. -/
def route46 : Chain :=
  ⟨⟨1542115090, 4831838208⟩, 29, [], 29⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1542115090 4831838208 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10955 (mod 32768): B = 1615400722 (mod 4831838208), clock 29, endpoint 129524069 + 387420489 z. -/
def route47 : Chain :=
  ⟨⟨1615400722, 4831838208⟩, 29, [], 29⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1615400722 4831838208 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 11093 (mod 32768): B = 1635749650 (mod 4831838208), clock 29, endpoint 43718555 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨1635749650, 4831838208⟩, 29, [], 29⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1635749650 4831838208 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 11102 (mod 32768): B = 1637076754 (mod 4831838208), clock 29, endpoint 4861559 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨1637076754, 4831838208⟩, 29, [], 29⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1637076754 4831838208 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 12167 (mod 32768): B = 1794117394 (mod 4831838208), clock 29, endpoint 47951237 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨1794117394, 4831838208⟩, 29, [], 29⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794117394 4831838208 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 12174 (mod 32768): B = 1795149586 (mod 4831838208), clock 29, endpoint 5330981 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨1795149586, 4831838208⟩, 29, [], 29⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1795149586 4831838208 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 13283 (mod 32768): B = 1958678290 (mod 4831838208), clock 29, endpoint 157048328 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨1958678290, 4831838208⟩, 29, [], 29⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1958678290 4831838208 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 13335 (mod 32768): B = 1966346002 (mod 4831838208), clock 29, endpoint 52554377 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨1966346002, 4831838208⟩, 29, [], 29⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1966346002 4831838208 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 13443 (mod 32768): B = 1982271250 (mod 4831838208), clock 29, endpoint 158940029 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨1982271250, 4831838208⟩, 29, [], 29⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1982271250 4831838208 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 13511 (mod 32768): B = 1992298258 (mod 4831838208), clock 29, endpoint 17749334 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨1992298258, 4831838208⟩, 29, [], 29⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1992298258 4831838208 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 13595 (mod 32768): B = 2004684562 (mod 4831838208), clock 29, endpoint 482211434 + 1162261467 z. -/
def route56 : Chain :=
  ⟨⟨2004684562, 4831838208⟩, 29, [], 29⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2004684562 4831838208 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 13637 (mod 32768): B = 2010877714 (mod 4831838208), clock 29, endpoint 53744573 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨2010877714, 4831838208⟩, 29, [], 29⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010877714 4831838208 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 13821 (mod 32768): B = 2038009618 (mod 4831838208), clock 29, endpoint 163409177 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨2038009618, 4831838208⟩, 29, [], 29⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2038009618 4831838208 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 13891 (mod 32768): B = 2048331538 (mod 4831838208), clock 29, endpoint 54745598 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨2048331538, 4831838208⟩, 29, [], 29⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2048331538 4831838208 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 14077 (mod 32768): B = 2075758354 (mod 4831838208), clock 29, endpoint 18492878 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨2075758354, 4831838208⟩, 29, [], 29⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2075758354 4831838208 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 14334 (mod 32768): B = 2113654546 (mod 4831838208), clock 29, endpoint 18830495 + 43046721 z. -/
def route61 : Chain :=
  ⟨⟨2113654546, 4831838208⟩, 29, [], 29⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2113654546 4831838208 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 14642 (mod 32768): B = 2159070994 (mod 4831838208), clock 29, endpoint 19235108 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨2159070994, 4831838208⟩, 29, [], 29⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2159070994 4831838208 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 14909 (mod 32768): B = 2198441746 (mod 4831838208), clock 29, endpoint 528818240 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨2198441746, 4831838208⟩, 29, [], 29⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2198441746 4831838208 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 15086 (mod 32768): B = 2224541458 (mod 4831838208), clock 29, endpoint 6606128 + 14348907 z. -/
def route64 : Chain :=
  ⟨⟨2224541458, 4831838208⟩, 29, [], 29⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2224541458 4831838208 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 15306 (mod 32768): B = 2256981778 (mod 4831838208), clock 29, endpoint 60322178 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨2256981778, 4831838208⟩, 29, [], 29⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2256981778 4831838208 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 15587 (mod 32768): B = 2298416914 (mod 4831838208), clock 29, endpoint 552866492 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨2298416914, 4831838208⟩, 29, [], 29⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2298416914 4831838208 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 16198 (mod 32768): B = 2388512530 (mod 4831838208), clock 29, endpoint 2364356 + 4782969 z. -/
def route67 : Chain :=
  ⟨⟨2388512530, 4831838208⟩, 29, [], 29⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2388512530 4831838208 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 16282 (mod 32768): B = 2400898834 (mod 4831838208), clock 29, endpoint 21389546 + 43046721 z. -/
def route68 : Chain :=
  ⟨⟨2400898834, 4831838208⟩, 29, [], 29⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2400898834 4831838208 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 16779 (mod 32768): B = 2474184466 (mod 4831838208), clock 29, endpoint 198382007 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨2474184466, 4831838208⟩, 29, [], 29⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2474184466 4831838208 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 17015 (mod 32768): B = 2508984082 (mod 4831838208), clock 29, endpoint 201172268 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨2508984082, 4831838208⟩, 29, [], 29⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2508984082 4831838208 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 17547 (mod 32768): B = 2587430674 (mod 4831838208), clock 29, endpoint 622386524 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨2587430674, 4831838208⟩, 29, [], 29⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2587430674 4831838208 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 17582 (mod 32768): B = 2592591634 (mod 4831838208), clock 29, endpoint 207875990 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨2592591634, 4831838208⟩, 29, [], 29⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2592591634 4831838208 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 17598 (mod 32768): B = 2594950930 (mod 4831838208), clock 29, endpoint 69355055 + 129140163 z. -/
def route73 : Chain :=
  ⟨⟨2594950930, 4831838208⟩, 29, [], 29⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2594950930 4831838208 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 17765 (mod 32768): B = 2619576082 (mod 4831838208), clock 29, endpoint 70013207 + 129140163 z. -/
def route74 : Chain :=
  ⟨⟨2619576082, 4831838208⟩, 29, [], 29⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2619576082 4831838208 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 18261 (mod 32768): B = 2692714258 (mod 4831838208), clock 29, endpoint 23989322 + 43046721 z. -/
def route75 : Chain :=
  ⟨⟨2692714258, 4831838208⟩, 29, [], 29⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2692714258 4831838208 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 18366 (mod 32768): B = 2708197138 (mod 4831838208), clock 29, endpoint 8042420 + 14348907 z. -/
def route76 : Chain :=
  ⟨⟨2708197138, 4831838208⟩, 29, [], 29⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2708197138 4831838208 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 19109 (mod 32768): B = 2817756946 (mod 4831838208), clock 29, endpoint 25103324 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨2817756946, 4831838208⟩, 29, [], 29⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2817756946 4831838208 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 19259 (mod 32768): B = 2839875346 (mod 4831838208), clock 29, endpoint 683110145 + 1162261467 z. -/
def route78 : Chain :=
  ⟨⟨2839875346, 4831838208⟩, 29, [], 29⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2839875346 4831838208 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 19293 (mod 32768): B = 2844888850 (mod 4831838208), clock 29, endpoint 76035125 + 129140163 z. -/
def route79 : Chain :=
  ⟨⟨2844888850, 4831838208⟩, 29, [], 29⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2844888850 4831838208 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 19319 (mod 32768): B = 2848722706 (mod 4831838208), clock 29, endpoint 685238312 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨2848722706, 4831838208⟩, 29, [], 29⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2848722706 4831838208 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 19506 (mod 32768): B = 2876296978 (mod 4831838208), clock 29, endpoint 25624856 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨2876296978, 4831838208⟩, 29, [], 29⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2876296978 4831838208 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 20061 (mod 32768): B = 2958135058 (mod 4831838208), clock 29, endpoint 8784650 + 14348907 z. -/
def route82 : Chain :=
  ⟨⟨2958135058, 4831838208⟩, 29, [], 29⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2958135058 4831838208 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 20423 (mod 32768): B = 3011514130 (mod 4831838208), clock 29, endpoint 80488505 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨3011514130, 4831838208⟩, 29, [], 29⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011514130 4831838208 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 20677 (mod 32768): B = 3048967954 (mod 4831838208), clock 29, endpoint 81489530 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨3048967954, 4831838208⟩, 29, [], 29⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3048967954 4831838208 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 20942 (mod 32768): B = 3088043794 (mod 4831838208), clock 29, endpoint 9170435 + 14348907 z. -/
def route85 : Chain :=
  ⟨⟨3088043794, 4831838208⟩, 29, [], 29⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3088043794 4831838208 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 20997 (mod 32768): B = 3096153874 (mod 4831838208), clock 29, endpoint 82750664 + 129140163 z. -/
def route86 : Chain :=
  ⟨⟨3096153874, 4831838208⟩, 29, [], 29⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3096153874 4831838208 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 21853 (mod 32768): B = 3222376210 (mod 4831838208), clock 29, endpoint 28708067 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨3222376210, 4831838208⟩, 29, [], 29⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3222376210 4831838208 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 22019 (mod 32768): B = 3246853906 (mod 4831838208), clock 29, endpoint 260335235 + 387420489 z. -/
def route88 : Chain :=
  ⟨⟨3246853906, 4831838208⟩, 29, [], 29⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3246853906 4831838208 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 22218 (mod 32768): B = 3276197650 (mod 4831838208), clock 29, endpoint 262688042 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨3276197650, 4831838208⟩, 29, [], 29⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3276197650 4831838208 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 22474 (mod 32768): B = 3313946386 (mod 4831838208), clock 29, endpoint 29523863 + 43046721 z. -/
def route90 : Chain :=
  ⟨⟨3313946386, 4831838208⟩, 29, [], 29⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3313946386 4831838208 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 22662 (mod 32768): B = 3341668114 (mod 4831838208), clock 29, endpoint 3307871 + 4782969 z. -/
def route91 : Chain :=
  ⟨⟨3341668114, 4831838208⟩, 29, [], 29⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3341668114 4831838208 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 22683 (mod 32768): B = 3344764690 (mod 4831838208), clock 29, endpoint 65169148367 + 94143178827 z. -/
def route92 : Chain :=
  ⟨⟨3344764690, 4831838208⟩, 29, [], 29⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3344764690 4831838208 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 23306 (mod 32768): B = 3436629778 (mod 4831838208), clock 29, endpoint 826654835 + 1162261467 z. -/
def route93 : Chain :=
  ⟨⟨3436629778, 4831838208⟩, 29, [], 29⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3436629778 4831838208 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 23821 (mod 32768): B = 3512569618 (mod 4831838208), clock 29, endpoint 3477044 + 4782969 z. -/
def route94 : Chain :=
  ⟨⟨3512569618, 4831838208⟩, 29, [], 29⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3512569618 4831838208 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 23994 (mod 32768): B = 3538079506 (mod 4831838208), clock 29, endpoint 94561976 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨3538079506, 4831838208⟩, 29, [], 29⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3538079506 4831838208 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 24762 (mod 32768): B = 3651325714 (mod 4831838208), clock 29, endpoint 292766096 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨3651325714, 4831838208⟩, 29, [], 29⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3651325714 4831838208 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 25435 (mod 32768): B = 3750563602 (mod 4831838208), clock 29, endpoint 902169191 + 1162261467 z. -/
def route97 : Chain :=
  ⟨⟨3750563602, 4831838208⟩, 29, [], 29⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3750563602 4831838208 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 25879 (mod 32768): B = 3816034066 (mod 4831838208), clock 29, endpoint 101990846 + 129140163 z. -/
def route98 : Chain :=
  ⟨⟨3816034066, 4831838208⟩, 29, [], 29⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816034066 4831838208 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 25885 (mod 32768): B = 3816918802 (mod 4831838208), clock 29, endpoint 11334944 + 14348907 z. -/
def route99 : Chain :=
  ⟨⟨3816918802, 4831838208⟩, 29, [], 29⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3816918802 4831838208 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 26021 (mod 32768): B = 3836972818 (mod 4831838208), clock 29, endpoint 102550475 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨3836972818, 4831838208⟩, 29, [], 29⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3836972818 4831838208 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 26350 (mod 32768): B = 3885485842 (mod 4831838208), clock 29, endpoint 34615694 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨3885485842, 4831838208⟩, 29, [], 29⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3885485842 4831838208 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 26366 (mod 32768): B = 3887845138 (mod 4831838208), clock 29, endpoint 11545571 + 14348907 z. -/
def route102 : Chain :=
  ⟨⟨3887845138, 4831838208⟩, 29, [], 29⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3887845138 4831838208 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 26595 (mod 32768): B = 3921612562 (mod 4831838208), clock 29, endpoint 104812634 + 129140163 z. -/
def route103 : Chain :=
  ⟨⟨3921612562, 4831838208⟩, 29, [], 29⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3921612562 4831838208 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 26811 (mod 32768): B = 3953463058 (mod 4831838208), clock 29, endpoint 950975093 + 1162261467 z. -/
def route104 : Chain :=
  ⟨⟨3953463058, 4831838208⟩, 29, [], 29⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3953463058 4831838208 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 26970 (mod 32768): B = 3976908562 (mod 4831838208), clock 29, endpoint 35430176 + 43046721 z. -/
def route105 : Chain :=
  ⟨⟨3976908562, 4831838208⟩, 29, [], 29⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3976908562 4831838208 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 27406 (mod 32768): B = 4041199378 (mod 4831838208), clock 29, endpoint 972079400 + 1162261467 z. -/
def route106 : Chain :=
  ⟨⟨4041199378, 4831838208⟩, 29, [], 29⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4041199378 4831838208 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 27575 (mod 32768): B = 4066119442 (mod 4831838208), clock 29, endpoint 108674858 + 129140163 z. -/
def route107 : Chain :=
  ⟨⟨4066119442, 4831838208⟩, 29, [], 29⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4066119442 4831838208 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 27591 (mod 32768): B = 4068478738 (mod 4831838208), clock 29, endpoint 36245972 + 43046721 z. -/
def route108 : Chain :=
  ⟨⟨4068478738, 4831838208⟩, 29, [], 29⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4068478738 4831838208 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 27690 (mod 32768): B = 4083076882 (mod 4831838208), clock 29, endpoint 109128080 + 129140163 z. -/
def route109 : Chain :=
  ⟨⟨4083076882, 4831838208⟩, 29, [], 29⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4083076882 4831838208 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 28423 (mod 32768): B = 4191162130 (mod 4831838208), clock 29, endpoint 1008151778 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨4191162130, 4831838208⟩, 29, [], 29⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4191162130 4831838208 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 28458 (mod 32768): B = 4196323090 (mod 4831838208), clock 29, endpoint 12461645 + 14348907 z. -/
def route111 : Chain :=
  ⟨⟨4196323090, 4831838208⟩, 29, [], 29⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4196323090 4831838208 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 28637 (mod 32768): B = 4222717714 (mod 4831838208), clock 29, endpoint 37620083 + 43046721 z. -/
def route112 : Chain :=
  ⟨⟨4222717714, 4831838208⟩, 29, [], 29⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4222717714 4831838208 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 28875 (mod 32768): B = 4257812242 (mod 4831838208), clock 29, endpoint 1024183946 + 1162261467 z. -/
def route113 : Chain :=
  ⟨⟨4257812242, 4831838208⟩, 29, [], 29⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4257812242 4831838208 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 29278 (mod 32768): B = 4317237010 (mod 4831838208), clock 29, endpoint 12820718 + 14348907 z. -/
def route114 : Chain :=
  ⟨⟨4317237010, 4831838208⟩, 29, [], 29⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4317237010 4831838208 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 29630 (mod 32768): B = 4369141522 (mod 4831838208), clock 29, endpoint 38924570 + 43046721 z. -/
def route115 : Chain :=
  ⟨⟨4369141522, 4831838208⟩, 29, [], 29⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4369141522 4831838208 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 29879 (mod 32768): B = 4405858066 (mod 4831838208), clock 29, endpoint 353265077 + 387420489 z. -/
def route116 : Chain :=
  ⟨⟨4405858066, 4831838208⟩, 29, [], 29⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4405858066 4831838208 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 30250 (mod 32768): B = 4460564242 (mod 4831838208), clock 29, endpoint 39739052 + 43046721 z. -/
def route117 : Chain :=
  ⟨⟨4460564242, 4831838208⟩, 29, [], 29⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4460564242 4831838208 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 30327 (mod 32768): B = 4471918354 (mod 4831838208), clock 29, endpoint 119520614 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨4471918354, 4831838208⟩, 29, [], 29⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4471918354 4831838208 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 30589 (mod 32768): B = 4510551826 (mod 4831838208), clock 29, endpoint 40184390 + 43046721 z. -/
def route119 : Chain :=
  ⟨⟨4510551826, 4831838208⟩, 29, [], 29⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4510551826 4831838208 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 31323 (mod 32768): B = 4618784530 (mod 4831838208), clock 29, endpoint 1111013048 + 1162261467 z. -/
def route120 : Chain :=
  ⟨⟨4618784530, 4831838208⟩, 29, [], 29⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4618784530 4831838208 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 31363 (mod 32768): B = 4624682770 (mod 4831838208), clock 29, endpoint 1112431826 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨4624682770, 4831838208⟩, 29, [], 29⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4624682770 4831838208 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 31790 (mod 32768): B = 4687646482 (mod 4831838208), clock 29, endpoint 125286365 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨4687646482, 4831838208⟩, 29, [], 29⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4687646482 4831838208 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 32099 (mod 32768): B = 4733210386 (mod 4831838208), clock 29, endpoint 126504146 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨4733210386, 4831838208⟩, 29, [], 29⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4733210386 4831838208 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 32445 (mod 32768): B = 4784230162 (mod 4831838208), clock 29, endpoint 14207528 + 14348907 z. -/
def route124 : Chain :=
  ⟨⟨4784230162, 4831838208⟩, 29, [], 29⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4784230162 4831838208 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 32558 (mod 32768): B = 4800892690 (mod 4831838208), clock 29, endpoint 14257010 + 14348907 z. -/
def route125 : Chain :=
  ⟨⟨4800892690, 4831838208⟩, 29, [], 29⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4800892690 4831838208 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 32570 (mod 32768): B = 4802662162 (mod 4831838208), clock 29, endpoint 128360378 + 129140163 z. -/
def route126 : Chain :=
  ⟨⟨4802662162, 4831838208⟩, 29, [], 29⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4802662162 4831838208 :=
  path (face J) hinv route126 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Depth15
