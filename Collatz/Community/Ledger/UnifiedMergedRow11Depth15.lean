import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,11) depth 15: 35 merged classes

Row (2,11) is `B = 93970 + 1179648 n` (mali's V J map n-70e7a5cbda).
Depth <= 14 merged classes were formalized separately; these are the
minimal equal-clock merged classes at depth 15 excluding subclasses
of mali's largest paid row-11 class `n = 59 (mod 64)` (6 excluded):
n = 233, 337, 959, 1034, 3833, 5699, 6825, 7986, 8041, 8297, 10251, 10761, 12466, 12651, 12777, 14630, 14898, 15027, 15161, 15874, 16649, 17027, 17131, 17493, 17627, 19563, 19817, 20137, 20338, 22066, 23027, 26731, 29147, 30714, 32333 (mod 32768).
Arms `B` and `9B-1` meet at equal clock 32, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 35/32768 of row parameter,
pairwise disjoint, disjoint from depth <= 14 classes and from the
largest paid class. Ternary overlap not computed, no net coverage
claimed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow11Depth15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 233 (mod 32768): B = 274951954 (mod 38654705664), clock 32, endpoint 918578 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨274951954, 38654705664⟩, 32, [], 32⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 274951954 38654705664 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 337 (mod 32768): B = 397635346 (mod 38654705664), clock 32, endpoint 1328447 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨397635346, 38654705664⟩, 32, [], 32⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 397635346 38654705664 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 959 (mod 32768): B = 1131376402 (mod 38654705664), clock 32, endpoint 3779777 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨1131376402, 38654705664⟩, 32, [], 32⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1131376402 38654705664 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1034 (mod 32768): B = 1219850002 (mod 38654705664), clock 32, endpoint 4075355 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨1219850002, 38654705664⟩, 32, [], 32⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1219850002 38654705664 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 3833 (mod 32768): B = 4521684754 (mod 38654705664), clock 32, endpoint 15106340 + 129140163 z. -/
def route4 : Chain :=
  ⟨⟨4521684754, 38654705664⟩, 32, [], 32⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4521684754 38654705664 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 5699 (mod 32768): B = 6722907922 (mod 38654705664), clock 32, endpoint 22460330 + 129140163 z. -/
def route5 : Chain :=
  ⟨⟨6722907922, 38654705664⟩, 32, [], 32⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6722907922 38654705664 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6825 (mod 32768): B = 8051191570 (mod 38654705664), clock 32, endpoint 80693840 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨8051191570, 38654705664⟩, 32, [], 32⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8051191570 38654705664 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 7986 (mod 32768): B = 9420762898 (mod 38654705664), clock 32, endpoint 10491167 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨9420762898, 38654705664⟩, 32, [], 32⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9420762898 38654705664 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 8041 (mod 32768): B = 9485643538 (mod 38654705664), clock 32, endpoint 95070773 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨9485643538, 38654705664⟩, 32, [], 32⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9485643538 38654705664 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 8297 (mod 32768): B = 9787633426 (mod 38654705664), clock 32, endpoint 10899722 + 43046721 z. -/
def route9 : Chain :=
  ⟨⟨9787633426, 38654705664⟩, 32, [], 32⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9787633426 38654705664 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 10251 (mod 32768): B = 12092665618 (mod 38654705664), clock 32, endpoint 40399967 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨12092665618, 38654705664⟩, 32, [], 32⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12092665618 38654705664 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 10761 (mod 32768): B = 12694286098 (mod 38654705664), clock 32, endpoint 127229699 + 387420489 z. -/
def route11 : Chain :=
  ⟨⟨12694286098, 38654705664⟩, 32, [], 32⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12694286098 38654705664 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 12466 (mod 32768): B = 14705585938 (mod 38654705664), clock 32, endpoint 49129382 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨14705585938, 38654705664⟩, 32, [], 32⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14705585938 38654705664 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 12651 (mod 32768): B = 14923820818 (mod 38654705664), clock 32, endpoint 16619492 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨14923820818, 38654705664⟩, 32, [], 32⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14923820818 38654705664 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 12777 (mod 32768): B = 15072456466 (mod 38654705664), clock 32, endpoint 50355047 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨15072456466, 38654705664⟩, 32, [], 32⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15072456466 38654705664 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 14630 (mod 32768): B = 17258344210 (mod 38654705664), clock 32, endpoint 19219268 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨17258344210, 38654705664⟩, 32, [], 32⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17258344210 38654705664 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 14898 (mod 32768): B = 17574489874 (mod 38654705664), clock 32, endpoint 58714004 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨17574489874, 38654705664⟩, 32, [], 32⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17574489874 38654705664 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 15027 (mod 32768): B = 17726664466 (mod 38654705664), clock 32, endpoint 19740800 + 43046721 z. -/
def route17 : Chain :=
  ⟨⟨17726664466, 38654705664⟩, 32, [], 32⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17726664466 38654705664 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 15161 (mod 32768): B = 17884737298 (mod 38654705664), clock 32, endpoint 59750498 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨17884737298, 38654705664⟩, 32, [], 32⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17884737298 38654705664 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 15874 (mod 32768): B = 18725826322 (mod 38654705664), clock 32, endpoint 20853488 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨18725826322, 38654705664⟩, 32, [], 32⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18725826322 38654705664 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 16649 (mod 32768): B = 19640053522 (mod 38654705664), clock 32, endpoint 196844318 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨19640053522, 38654705664⟩, 32, [], 32⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19640053522 38654705664 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 17027 (mod 32768): B = 20085960466 (mod 38654705664), clock 32, endpoint 67104488 + 129140163 z. -/
def route21 : Chain :=
  ⟨⟨20085960466, 38654705664⟩, 32, [], 32⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20085960466 38654705664 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 17131 (mod 32768): B = 20208643858 (mod 38654705664), clock 32, endpoint 67514357 + 129140163 z. -/
def route22 : Chain :=
  ⟨⟨20208643858, 38654705664⟩, 32, [], 32⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20208643858 38654705664 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 17493 (mod 32768): B = 20635676434 (mod 38654705664), clock 32, endpoint 206823044 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨20635676434, 38654705664⟩, 32, [], 32⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20635676434 38654705664 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 17627 (mod 32768): B = 20793749266 (mod 38654705664), clock 32, endpoint 23156372 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨20793749266, 38654705664⟩, 32, [], 32⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20793749266 38654705664 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 19563 (mod 32768): B = 23077547794 (mod 38654705664), clock 32, endpoint 77098979 + 129140163 z. -/
def route25 : Chain :=
  ⟨⟨23077547794, 38654705664⟩, 32, [], 32⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23077547794 38654705664 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 19817 (mod 32768): B = 23377178386 (mod 38654705664), clock 32, endpoint 78100004 + 129140163 z. -/
def route26 : Chain :=
  ⟨⟨23377178386, 38654705664⟩, 32, [], 32⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23377178386 38654705664 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 20137 (mod 32768): B = 23754665746 (mod 38654705664), clock 32, endpoint 79361138 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨23754665746, 38654705664⟩, 32, [], 32⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23754665746 38654705664 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 20338 (mod 32768): B = 23991774994 (mod 38654705664), clock 32, endpoint 80153288 + 129140163 z. -/
def route28 : Chain :=
  ⟨⟨23991774994, 38654705664⟩, 32, [], 32⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23991774994 38654705664 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 22066 (mod 32768): B = 26030206738 (mod 38654705664), clock 32, endpoint 28987805 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨26030206738, 38654705664⟩, 32, [], 32⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26030206738 38654705664 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 23027 (mod 32768): B = 27163848466 (mod 38654705664), clock 32, endpoint 30250253 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨27163848466, 38654705664⟩, 32, [], 32⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27163848466 38654705664 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 26731 (mod 32768): B = 31533264658 (mod 38654705664), clock 32, endpoint 35116130 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨31533264658, 38654705664⟩, 32, [], 32⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31533264658 38654705664 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 29147 (mod 32768): B = 34383294226 (mod 38654705664), clock 32, endpoint 114869954 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨34383294226, 38654705664⟩, 32, [], 32⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34383294226 38654705664 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 30714 (mod 32768): B = 36231802642 (mod 38654705664), clock 32, endpoint 121045571 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨36231802642, 38654705664⟩, 32, [], 32⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36231802642 38654705664 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 32333 (mod 32768): B = 38141652754 (mod 38654705664), clock 32, endpoint 382278368 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨38141652754, 38654705664⟩, 32, [], 32⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38141652754 38654705664 :=
  path (face J) hinv route34 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow11Depth15
