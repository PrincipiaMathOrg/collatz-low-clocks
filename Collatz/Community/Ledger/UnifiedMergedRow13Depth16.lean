import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,13) depth 16: 71 merged classes

Row (2,13) is `B = 4222738 + 4718592 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow13Depth15 n-92a713cd37 and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 3075, 3587, 4666, 5163, 5570, 5910, 6139, 6155, 8715, 9288, 10754, 13314, 13487, 13622, 15753, 16107, 16486, 16930, 17291, 17458, 17915, 18715, 19490, 21326, 23490, 23803, 26166, 26179, 26891, 27655, 29067, 29643, 30286, 31944, 33014, 34043, 34171, 34754, 34955, 35150, 35458, 35747, 35819, 39482, 39507, 40226, 40347, 41419, 42206, 42507, 43907, 44342, 45195, 45854, 47307, 49387, 49486, 50370, 50923, 52786, 52918, 53534, 53570, 54082, 57385, 57547, 57675, 60163, 61494, 62983, 63222 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 35, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 71/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from
mali's largest paid row-13 class `n = 23 (mod 32)` (further
depth-16 minimal classes excluded as largest subclasses are listed
in the note). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow13Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 3075 (mod 65536): B = 14513893138 (mod 309237645312), clock 35, endpoint 54550082 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨14513893138, 309237645312⟩, 35, [], 35⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14513893138 309237645312 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 3587 (mod 65536): B = 16929812242 (mod 309237645312), clock 35, endpoint 190890749 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨16929812242, 309237645312⟩, 35, [], 35⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16929812242 309237645312 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 4666 (mod 65536): B = 22021173010 (mod 309237645312), clock 35, endpoint 27588665 + 387420489 z. -/
def route2 : Chain :=
  ⟨⟨22021173010, 309237645312⟩, 35, [], 35⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22021173010 309237645312 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 5163 (mod 65536): B = 24366313234 (mod 309237645312), clock 35, endpoint 91580141 + 1162261467 z. -/
def route3 : Chain :=
  ⟨⟨24366313234, 309237645312⟩, 35, [], 35⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24366313234 309237645312 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 5570 (mod 65536): B = 26286780178 (mod 309237645312), clock 35, endpoint 98798165 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨26286780178, 309237645312⟩, 35, [], 35⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26286780178 309237645312 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 5910 (mod 65536): B = 27891101458 (mod 309237645312), clock 35, endpoint 34942655 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨27891101458, 309237645312⟩, 35, [], 35⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27891101458 309237645312 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 6139 (mod 65536): B = 28971659026 (mod 309237645312), clock 35, endpoint 108889211 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨28971659026, 309237645312⟩, 35, [], 35⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28971659026 309237645312 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 6155 (mod 65536): B = 29047156498 (mod 309237645312), clock 35, endpoint 36390989 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨29047156498, 309237645312⟩, 35, [], 35⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29047156498 309237645312 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 8715 (mod 65536): B = 41126752018 (mod 309237645312), clock 35, endpoint 154573805 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨41126752018, 309237645312⟩, 35, [], 35⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41126752018 309237645312 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 9288 (mod 65536): B = 43830505234 (mod 309237645312), clock 35, endpoint 18303977 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨43830505234, 309237645312⟩, 35, [], 35⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43830505234 309237645312 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 10754 (mod 65536): B = 50747961106 (mod 309237645312), clock 35, endpoint 63578288 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨50747961106, 309237645312⟩, 35, [], 35⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50747961106 309237645312 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 13314 (mod 65536): B = 62827556626 (mod 309237645312), clock 35, endpoint 236135702 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨62827556626, 309237645312⟩, 35, [], 35⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62827556626 309237645312 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 13487 (mod 65536): B = 63643873042 (mod 309237645312), clock 35, endpoint 79734602 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨63643873042, 309237645312⟩, 35, [], 35⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63643873042 309237645312 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 13622 (mod 65536): B = 64280882962 (mod 309237645312), clock 35, endpoint 241597991 + 1162261467 z. -/
def route13 : Chain :=
  ⟨⟨64280882962, 309237645312⟩, 35, [], 35⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64280882962 309237645312 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 15753 (mod 65536): B = 74336202514 (mod 309237645312), clock 35, endpoint 31043405 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨74336202514, 309237645312⟩, 35, [], 35⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74336202514 309237645312 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 16107 (mod 65536): B = 76006584082 (mod 309237645312), clock 35, endpoint 95222909 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨76006584082, 309237645312⟩, 35, [], 35⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76006584082 309237645312 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 16486 (mod 65536): B = 77794930450 (mod 309237645312), clock 35, endpoint 97463393 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨77794930450, 309237645312⟩, 35, [], 35⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77794930450 309237645312 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 16930 (mod 65536): B = 79889985298 (mod 309237645312), clock 35, endpoint 100088129 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨79889985298, 309237645312⟩, 35, [], 35⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79889985298 309237645312 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 17291 (mod 65536): B = 81593397010 (mod 309237645312), clock 35, endpoint 306666614 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨81593397010, 309237645312⟩, 35, [], 35⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81593397010 309237645312 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 17458 (mod 65536): B = 82381401874 (mod 309237645312), clock 35, endpoint 103209437 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨82381401874, 309237645312⟩, 35, [], 35⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82381401874 309237645312 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 17915 (mod 65536): B = 84537798418 (mod 309237645312), clock 35, endpoint 317733068 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨84537798418, 309237645312⟩, 35, [], 35⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84537798418 309237645312 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 18715 (mod 65536): B = 88312672018 (mod 309237645312), clock 35, endpoint 331920830 + 1162261467 z. -/
def route21 : Chain :=
  ⟨⟨88312672018, 309237645312⟩, 35, [], 35⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88312672018 309237645312 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 19490 (mod 65536): B = 91969580818 (mod 309237645312), clock 35, endpoint 345665225 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨91969580818, 309237645312⟩, 35, [], 35⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91969580818 309237645312 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 21326 (mod 65536): B = 100632915730 (mod 309237645312), clock 35, endpoint 14008376 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨100632915730, 309237645312⟩, 35, [], 35⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100632915730 309237645312 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 23490 (mod 65536): B = 110843948818 (mod 309237645312), clock 35, endpoint 416604035 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨110843948818, 309237645312⟩, 35, [], 35⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110843948818 309237645312 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 23803 (mod 65536): B = 112320868114 (mod 309237645312), clock 35, endpoint 1266464990 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨112320868114, 309237645312⟩, 35, [], 35⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112320868114 309237645312 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 26166 (mod 65536): B = 123470901010 (mod 309237645312), clock 35, endpoint 154687367 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨123470901010, 309237645312⟩, 35, [], 35⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123470901010 309237645312 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 26179 (mod 65536): B = 123532242706 (mod 309237645312), clock 35, endpoint 464292650 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨123532242706, 309237645312⟩, 35, [], 35⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123532242706 309237645312 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 26891 (mod 65536): B = 126891880210 (mod 309237645312), clock 35, endpoint 4292277824 + 10460353203 z. -/
def route28 : Chain :=
  ⟨⟨126891880210, 309237645312⟩, 35, [], 35⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126891880210 309237645312 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 27655 (mod 65536): B = 130496884498 (mod 309237645312), clock 35, endpoint 163489691 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨130496884498, 309237645312⟩, 35, [], 35⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130496884498 309237645312 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 29067 (mod 65536): B = 137159536402 (mod 309237645312), clock 35, endpoint 515510471 + 1162261467 z. -/
def route30 : Chain :=
  ⟨⟨137159536402, 309237645312⟩, 35, [], 35⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137159536402 309237645312 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 29643 (mod 65536): B = 139877445394 (mod 309237645312), clock 35, endpoint 525725660 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨139877445394, 309237645312⟩, 35, [], 35⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139877445394 309237645312 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 30286 (mod 65536): B = 142911500050 (mod 309237645312), clock 35, endpoint 59681009 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨142911500050, 309237645312⟩, 35, [], 35⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142911500050 309237645312 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 31944 (mod 65536): B = 150734925586 (mod 309237645312), clock 35, endpoint 62948135 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨150734925586, 309237645312⟩, 35, [], 35⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150734925586 309237645312 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 33014 (mod 65536): B = 155783819026 (mod 309237645312), clock 35, endpoint 195169781 + 387420489 z. -/
def route34 : Chain :=
  ⟨⟨155783819026, 309237645312⟩, 35, [], 35⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155783819026 309237645312 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 34043 (mod 65536): B = 160639250194 (mod 309237645312), clock 35, endpoint 603758351 + 1162261467 z. -/
def route35 : Chain :=
  ⟨⟨160639250194, 309237645312⟩, 35, [], 35⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 160639250194 309237645312 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 34171 (mod 65536): B = 161243229970 (mod 309237645312), clock 35, endpoint 1818085178 + 3486784401 z. -/
def route36 : Chain :=
  ⟨⟨161243229970, 309237645312⟩, 35, [], 35⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 161243229970 309237645312 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 34754 (mod 65536): B = 163994169106 (mod 309237645312), clock 35, endpoint 1849103174 + 3486784401 z. -/
def route37 : Chain :=
  ⟨⟨163994169106, 309237645312⟩, 35, [], 35⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 163994169106 309237645312 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 34955 (mod 65536): B = 164942606098 (mod 309237645312), clock 35, endpoint 1859797199 + 3486784401 z. -/
def route38 : Chain :=
  ⟨⟨164942606098, 309237645312⟩, 35, [], 35⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 164942606098 309237645312 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 35150 (mod 65536): B = 165862731538 (mod 309237645312), clock 35, endpoint 69265631 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨165862731538, 309237645312⟩, 35, [], 35⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165862731538 309237645312 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 35458 (mod 65536): B = 167316057874 (mod 309237645312), clock 35, endpoint 209617652 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨167316057874, 309237645312⟩, 35, [], 35⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 167316057874 309237645312 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 35747 (mod 65536): B = 168679730962 (mod 309237645312), clock 35, endpoint 211326095 + 387420489 z. -/
def route41 : Chain :=
  ⟨⟨168679730962, 309237645312⟩, 35, [], 35⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 168679730962 309237645312 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 35819 (mod 65536): B = 169019469586 (mod 309237645312), clock 35, endpoint 635255183 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨169019469586, 309237645312⟩, 35, [], 35⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 169019469586 309237645312 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 39482 (mod 65536): B = 186303672082 (mod 309237645312), clock 35, endpoint 700217399 + 1162261467 z. -/
def route43 : Chain :=
  ⟨⟨186303672082, 309237645312⟩, 35, [], 35⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186303672082 309237645312 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 39507 (mod 65536): B = 186421636882 (mod 309237645312), clock 35, endpoint 700660766 + 1162261467 z. -/
def route44 : Chain :=
  ⟨⟨186421636882, 309237645312⟩, 35, [], 35⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 186421636882 309237645312 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 40226 (mod 65536): B = 189814304530 (mod 309237645312), clock 35, endpoint 713412017 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨189814304530, 309237645312⟩, 35, [], 35⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189814304530 309237645312 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 40347 (mod 65536): B = 190385254162 (mod 309237645312), clock 35, endpoint 2146673747 + 3486784401 z. -/
def route46 : Chain :=
  ⟨⟨190385254162, 309237645312⟩, 35, [], 35⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 190385254162 309237645312 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 41419 (mod 65536): B = 195443584786 (mod 309237645312), clock 35, endpoint 734569517 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨195443584786, 309237645312⟩, 35, [], 35⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195443584786 309237645312 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 42206 (mod 65536): B = 199157116690 (mod 309237645312), clock 35, endpoint 249508910 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨199157116690, 309237645312⟩, 35, [], 35⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 199157116690 309237645312 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 42507 (mod 65536): B = 200577412882 (mod 309237645312), clock 35, endpoint 2261594621 + 3486784401 z. -/
def route49 : Chain :=
  ⟨⟨200577412882, 309237645312⟩, 35, [], 35⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 200577412882 309237645312 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 43907 (mod 65536): B = 207183441682 (mod 309237645312), clock 35, endpoint 778693457 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨207183441682, 309237645312⟩, 35, [], 35⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 207183441682 309237645312 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 44342 (mod 65536): B = 209236029202 (mod 309237645312), clock 35, endpoint 262136018 + 387420489 z. -/
def route51 : Chain :=
  ⟨⟨209236029202, 309237645312⟩, 35, [], 35⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209236029202 309237645312 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 45195 (mod 65536): B = 213260988178 (mod 309237645312), clock 35, endpoint 801535754 + 1162261467 z. -/
def route52 : Chain :=
  ⟨⟨213260988178, 309237645312⟩, 35, [], 35⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213260988178 309237645312 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 45854 (mod 65536): B = 216370540306 (mod 309237645312), clock 35, endpoint 90358103 + 129140163 z. -/
def route53 : Chain :=
  ⟨⟨216370540306, 309237645312⟩, 35, [], 35⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 216370540306 309237645312 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 47307 (mod 65536): B = 223226654482 (mod 309237645312), clock 35, endpoint 2516974337 + 3486784401 z. -/
def route54 : Chain :=
  ⟨⟨223226654482, 309237645312⟩, 35, [], 35⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223226654482 309237645312 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 49387 (mod 65536): B = 233041325842 (mod 309237645312), clock 35, endpoint 291959876 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨233041325842, 309237645312⟩, 35, [], 35⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233041325842 309237645312 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 49486 (mod 65536): B = 233508466450 (mod 309237645312), clock 35, endpoint 32505014 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨233508466450, 309237645312⟩, 35, [], 35⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 233508466450 309237645312 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 50370 (mod 65536): B = 237679701778 (mod 309237645312), clock 35, endpoint 893312840 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨237679701778, 309237645312⟩, 35, [], 35⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237679701778 309237645312 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 50923 (mod 65536): B = 240289083154 (mod 309237645312), clock 35, endpoint 903120131 + 1162261467 z. -/
def route58 : Chain :=
  ⟨⟨240289083154, 309237645312⟩, 35, [], 35⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 240289083154 309237645312 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 52786 (mod 65536): B = 249079820050 (mod 309237645312), clock 35, endpoint 312053294 + 387420489 z. -/
def route59 : Chain :=
  ⟨⟨249079820050, 309237645312⟩, 35, [], 35⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249079820050 309237645312 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 52918 (mod 65536): B = 249702674194 (mod 309237645312), clock 35, endpoint 312833621 + 387420489 z. -/
def route60 : Chain :=
  ⟨⟨249702674194, 309237645312⟩, 35, [], 35⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249702674194 309237645312 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 53534 (mod 65536): B = 252609326866 (mod 309237645312), clock 35, endpoint 316475147 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨252609326866, 309237645312⟩, 35, [], 35⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252609326866 309237645312 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 53570 (mod 65536): B = 252779196178 (mod 309237645312), clock 35, endpoint 950063888 + 1162261467 z. -/
def route62 : Chain :=
  ⟨⟨252779196178, 309237645312⟩, 35, [], 35⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252779196178 309237645312 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 54082 (mod 65536): B = 255195115282 (mod 309237645312), clock 35, endpoint 2877432167 + 3486784401 z. -/
def route63 : Chain :=
  ⟨⟨255195115282, 309237645312⟩, 35, [], 35⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 255195115282 309237645312 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 57385 (mod 65536): B = 270780624658 (mod 309237645312), clock 35, endpoint 339240593 + 387420489 z. -/
def route64 : Chain :=
  ⟨⟨270780624658, 309237645312⟩, 35, [], 35⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 270780624658 309237645312 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 57547 (mod 65536): B = 271545036562 (mod 309237645312), clock 35, endpoint 1020594800 + 1162261467 z. -/
def route65 : Chain :=
  ⟨⟨271545036562, 309237645312⟩, 35, [], 35⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 271545036562 309237645312 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 57675 (mod 65536): B = 272149016338 (mod 309237645312), clock 35, endpoint 3068594525 + 3486784401 z. -/
def route66 : Chain :=
  ⟨⟨272149016338, 309237645312⟩, 35, [], 35⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272149016338 309237645312 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 60163 (mod 65536): B = 283888873234 (mod 309237645312), clock 35, endpoint 3200966345 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨283888873234, 309237645312⟩, 35, [], 35⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 283888873234 309237645312 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 61494 (mod 65536): B = 290169319186 (mod 309237645312), clock 35, endpoint 363531224 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨290169319186, 309237645312⟩, 35, [], 35⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 290169319186 309237645312 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 62983 (mod 65536): B = 297195302674 (mod 309237645312), clock 35, endpoint 372333548 + 387420489 z. -/
def route69 : Chain :=
  ⟨⟨297195302674, 309237645312⟩, 35, [], 35⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 297195302674 309237645312 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 63222 (mod 65536): B = 298323046162 (mod 309237645312), clock 35, endpoint 373746413 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨298323046162, 309237645312⟩, 35, [], 35⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 298323046162 309237645312 :=
  path (face J) hinv route70 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow13Depth16
