import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6) depth 13: eighty-three merged classes

Row (2,6) is `B = 1810 + 36864 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow6, UnifiedMergedRow6Deep, UnifiedMergedRow6Depth12);
these are the minimal equal-clock merged classes at depth 13:
n = 150 mod 8192, n = 177 mod 8192, n = 216 mod 8192, n = 509 mod 8192, n = 574 mod 8192, n = 612 mod 8192, n = 621 mod 8192, n = 792 mod 8192, n = 817 mod 8192, n = 919 mod 8192, n = 934 mod 8192, n = 1031 mod 8192, n = 1072 mod 8192, n = 1223 mod 8192, n = 1432 mod 8192, n = 1758 mod 8192, n = 1825 mod 8192, n = 1932 mod 8192, n = 2143 mod 8192, n = 2188 mod 8192, n = 2334 mod 8192, n = 2440 mod 8192, n = 2448 mod 8192, n = 2591 mod 8192, n = 2633 mod 8192, n = 3001 mod 8192, n = 3307 mod 8192, n = 3398 mod 8192, n = 3402 mod 8192, n = 3444 mod 8192, n = 3599 mod 8192, n = 3678 mod 8192, n = 3817 mod 8192, n = 3840 mod 8192, n = 3922 mod 8192, n = 3974 mod 8192, n = 4167 mod 8192, n = 4193 mod 8192, n = 4222 mod 8192, n = 4398 mod 8192, n = 4485 mod 8192, n = 4775 mod 8192, n = 4789 mod 8192, n = 4808 mod 8192, n = 4900 mod 8192, n = 4908 mod 8192, n = 5026 mod 8192, n = 5084 mod 8192, n = 5185 mod 8192, n = 5218 mod 8192, n = 5309 mod 8192, n = 5318 mod 8192, n = 5365 mod 8192, n = 5588 mod 8192, n = 5609 mod 8192, n = 5762 mod 8192, n = 5800 mod 8192, n = 6005 mod 8192, n = 6076 mod 8192, n = 6210 mod 8192, n = 6245 mod 8192, n = 6256 mod 8192, n = 6448 mod 8192, n = 6603 mod 8192, n = 6804 mod 8192, n = 7009 mod 8192, n = 7051 mod 8192, n = 7053 mod 8192, n = 7072 mod 8192, n = 7092 mod 8192, n = 7214 mod 8192, n = 7218 mod 8192, n = 7254 mod 8192, n = 7289 mod 8192, n = 7383 mod 8192, n = 7510 mod 8192, n = 7624 mod 8192, n = 7666 mod 8192, n = 7793 mod 8192, n = 7900 mod 8192, n = 7946 mod 8192, n = 7973 mod 8192, n = 8034 mod 8192.
Arms `B` and `9B-1` meet at equal clock 25, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 83/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from mali's
largest paid row-6 class `n = 106 (mod 128)` (none of the 83 is a
largest subclass). No completeness claim vs mali splitting; ternary
overlap not computed, so no net coverage claimed. Rest of row, both
callbacks, Collatz remain open; Unified Height-1 alone would not
prove Collatz. -/

namespace CollatzConjecture.UnifiedMergedRow6Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 150 (mod 8192): B = 5531410 (mod 301989888), clock 25, endpoint 87608 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨5531410, 301989888⟩, 25, [], 25⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531410 301989888 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 177 (mod 8192): B = 6526738 (mod 301989888), clock 25, endpoint 2791037 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨6526738, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6526738 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 216 (mod 8192): B = 7964434 (mod 301989888), clock 25, endpoint 1135280 + 43046721 z. -/
def route2 : Chain :=
  ⟨⟨7964434, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7964434 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 509 (mod 8192): B = 18765586 (mod 301989888), clock 25, endpoint 8024744 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨18765586, 301989888⟩, 25, [], 25⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18765586 301989888 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 574 (mod 8192): B = 21161746 (mod 301989888), clock 25, endpoint 1005491 + 14348907 z. -/
def route4 : Chain :=
  ⟨⟨21161746, 301989888⟩, 25, [], 25⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21161746 301989888 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 612 (mod 8192): B = 22562578 (mod 301989888), clock 25, endpoint 3216152 + 43046721 z. -/
def route5 : Chain :=
  ⟨⟨22562578, 301989888⟩, 25, [], 25⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22562578 301989888 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 621 (mod 8192): B = 22894354 (mod 301989888), clock 25, endpoint 3263444 + 43046721 z. -/
def route6 : Chain :=
  ⟨⟨22894354, 301989888⟩, 25, [], 25⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22894354 301989888 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 792 (mod 8192): B = 29198098 (mod 301989888), clock 25, endpoint 12486008 + 129140163 z. -/
def route7 : Chain :=
  ⟨⟨29198098, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29198098 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 817 (mod 8192): B = 30119698 (mod 301989888), clock 25, endpoint 4293371 + 43046721 z. -/
def route8 : Chain :=
  ⟨⟨30119698, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30119698 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 919 (mod 8192): B = 33879826 (mod 301989888), clock 25, endpoint 14488058 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨33879826, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33879826 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 934 (mod 8192): B = 34432786 (mod 301989888), clock 25, endpoint 14724524 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨34432786, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34432786 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1031 (mod 8192): B = 38008594 (mod 301989888), clock 25, endpoint 5417882 + 43046721 z. -/
def route11 : Chain :=
  ⟨⟨38008594, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38008594 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1072 (mod 8192): B = 39520018 (mod 301989888), clock 25, endpoint 5633327 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨39520018, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39520018 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 1223 (mod 8192): B = 45086482 (mod 301989888), clock 25, endpoint 19280369 + 129140163 z. -/
def route13 : Chain :=
  ⟨⟨45086482, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45086482 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 1432 (mod 8192): B = 52791058 (mod 301989888), clock 25, endpoint 7525028 + 43046721 z. -/
def route14 : Chain :=
  ⟨⟨52791058, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52791058 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1758 (mod 8192): B = 64808722 (mod 301989888), clock 25, endpoint 9238070 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨64808722, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64808722 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1825 (mod 8192): B = 67278610 (mod 301989888), clock 25, endpoint 3196712 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨67278610, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67278610 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1932 (mod 8192): B = 71223058 (mod 301989888), clock 25, endpoint 1128044 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨71223058, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71223058 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 2143 (mod 8192): B = 79001362 (mod 301989888), clock 25, endpoint 3753713 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨79001362, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79001362 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2188 (mod 8192): B = 80660242 (mod 301989888), clock 25, endpoint 3832535 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨80660242, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80660242 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 2334 (mod 8192): B = 86042386 (mod 301989888), clock 25, endpoint 1362755 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨86042386, 301989888⟩, 25, [], 25⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86042386 301989888 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 2440 (mod 8192): B = 89949970 (mod 301989888), clock 25, endpoint 4273931 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨89949970, 301989888⟩, 25, [], 25⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89949970 301989888 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 2448 (mod 8192): B = 90244882 (mod 301989888), clock 25, endpoint 4287944 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨90244882, 301989888⟩, 25, [], 25⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 90244882 301989888 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 2591 (mod 8192): B = 95516434 (mod 301989888), clock 25, endpoint 13615256 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨95516434, 301989888⟩, 25, [], 25⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95516434 301989888 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 2633 (mod 8192): B = 97064722 (mod 301989888), clock 25, endpoint 124523588 + 387420489 z. -/
def route24 : Chain :=
  ⟨⟨97064722, 301989888⟩, 25, [], 25⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97064722 301989888 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 3001 (mod 8192): B = 110630674 (mod 301989888), clock 25, endpoint 15769694 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨110630674, 301989888⟩, 25, [], 25⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110630674 301989888 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 3307 (mod 8192): B = 121911058 (mod 301989888), clock 25, endpoint 17377640 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨121911058, 301989888⟩, 25, [], 25⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121911058 301989888 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 3398 (mod 8192): B = 125265682 (mod 301989888), clock 25, endpoint 17855822 + 43046721 z. -/
def route27 : Chain :=
  ⟨⟨125265682, 301989888⟩, 25, [], 25⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125265682 301989888 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 3402 (mod 8192): B = 125413138 (mod 301989888), clock 25, endpoint 5958947 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨125413138, 301989888⟩, 25, [], 25⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125413138 301989888 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 3444 (mod 8192): B = 126961426 (mod 301989888), clock 25, endpoint 6032513 + 14348907 z. -/
def route29 : Chain :=
  ⟨⟨126961426, 301989888⟩, 25, [], 25⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126961426 301989888 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 3599 (mod 8192): B = 132675346 (mod 301989888), clock 25, endpoint 6304007 + 14348907 z. -/
def route30 : Chain :=
  ⟨⟨132675346, 301989888⟩, 25, [], 25⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132675346 301989888 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 3678 (mod 8192): B = 135587602 (mod 301989888), clock 25, endpoint 6442382 + 14348907 z. -/
def route31 : Chain :=
  ⟨⟨135587602, 301989888⟩, 25, [], 25⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135587602 301989888 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 3817 (mod 8192): B = 140711698 (mod 301989888), clock 25, endpoint 60172652 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨140711698, 301989888⟩, 25, [], 25⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140711698 301989888 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 3840 (mod 8192): B = 141559570 (mod 301989888), clock 25, endpoint 2242046 + 4782969 z. -/
def route33 : Chain :=
  ⟨⟨141559570, 301989888⟩, 25, [], 25⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141559570 301989888 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 3922 (mod 8192): B = 144582418 (mod 301989888), clock 25, endpoint 20609297 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨144582418, 301989888⟩, 25, [], 25⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144582418 301989888 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 3974 (mod 8192): B = 146499346 (mod 301989888), clock 25, endpoint 2320283 + 4782969 z. -/
def route35 : Chain :=
  ⟨⟨146499346, 301989888⟩, 25, [], 25⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 146499346 301989888 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4167 (mod 8192): B = 153614098 (mod 301989888), clock 25, endpoint 21896705 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨153614098, 301989888⟩, 25, [], 25⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 153614098 301989888 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4193 (mod 8192): B = 154572562 (mod 301989888), clock 25, endpoint 7344443 + 14348907 z. -/
def route37 : Chain :=
  ⟨⟨154572562, 301989888⟩, 25, [], 25⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 154572562 301989888 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4222 (mod 8192): B = 155641618 (mod 301989888), clock 25, endpoint 7395239 + 14348907 z. -/
def route38 : Chain :=
  ⟨⟨155641618, 301989888⟩, 25, [], 25⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 155641618 301989888 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4398 (mod 8192): B = 162129682 (mod 301989888), clock 25, endpoint 7703516 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨162129682, 301989888⟩, 25, [], 25⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 162129682 301989888 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4485 (mod 8192): B = 165336850 (mod 301989888), clock 25, endpoint 23567708 + 43046721 z. -/
def route40 : Chain :=
  ⟨⟨165336850, 301989888⟩, 25, [], 25⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 165336850 301989888 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4775 (mod 8192): B = 176027410 (mod 301989888), clock 25, endpoint 25091579 + 43046721 z. -/
def route41 : Chain :=
  ⟨⟨176027410, 301989888⟩, 25, [], 25⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176027410 301989888 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4789 (mod 8192): B = 176543506 (mod 301989888), clock 25, endpoint 25165145 + 43046721 z. -/
def route42 : Chain :=
  ⟨⟨176543506, 301989888⟩, 25, [], 25⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 176543506 301989888 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4808 (mod 8192): B = 177243922 (mod 301989888), clock 25, endpoint 8421662 + 14348907 z. -/
def route43 : Chain :=
  ⟨⟨177243922, 301989888⟩, 25, [], 25⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 177243922 301989888 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4900 (mod 8192): B = 180635410 (mod 301989888), clock 25, endpoint 8582807 + 14348907 z. -/
def route44 : Chain :=
  ⟨⟨180635410, 301989888⟩, 25, [], 25⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180635410 301989888 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4908 (mod 8192): B = 180930322 (mod 301989888), clock 25, endpoint 8596820 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨180930322, 301989888⟩, 25, [], 25⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 180930322 301989888 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5026 (mod 8192): B = 185280274 (mod 301989888), clock 25, endpoint 79231547 + 129140163 z. -/
def route46 : Chain :=
  ⟨⟨185280274, 301989888⟩, 25, [], 25⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 185280274 301989888 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5084 (mod 8192): B = 187418386 (mod 301989888), clock 25, endpoint 8905097 + 14348907 z. -/
def route47 : Chain :=
  ⟨⟨187418386, 301989888⟩, 25, [], 25⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 187418386 301989888 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5185 (mod 8192): B = 191141650 (mod 301989888), clock 25, endpoint 27246017 + 43046721 z. -/
def route48 : Chain :=
  ⟨⟨191141650, 301989888⟩, 25, [], 25⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 191141650 301989888 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5218 (mod 8192): B = 192358162 (mod 301989888), clock 25, endpoint 9139808 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨192358162, 301989888⟩, 25, [], 25⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 192358162 301989888 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5309 (mod 8192): B = 195712786 (mod 301989888), clock 25, endpoint 83692808 + 129140163 z. -/
def route50 : Chain :=
  ⟨⟨195712786, 301989888⟩, 25, [], 25⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 195712786 301989888 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5318 (mod 8192): B = 196044562 (mod 301989888), clock 25, endpoint 9314966 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨196044562, 301989888⟩, 25, [], 25⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 196044562 301989888 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5365 (mod 8192): B = 197777170 (mod 301989888), clock 25, endpoint 84575603 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨197777170, 301989888⟩, 25, [], 25⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 197777170 301989888 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5588 (mod 8192): B = 205997842 (mod 301989888), clock 25, endpoint 29363672 + 43046721 z. -/
def route53 : Chain :=
  ⟨⟨205997842, 301989888⟩, 25, [], 25⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 205997842 301989888 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 5609 (mod 8192): B = 206771986 (mod 301989888), clock 25, endpoint 29474021 + 43046721 z. -/
def route54 : Chain :=
  ⟨⟨206771986, 301989888⟩, 25, [], 25⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 206771986 301989888 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 5762 (mod 8192): B = 212412178 (mod 301989888), clock 25, endpoint 10092665 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨212412178, 301989888⟩, 25, [], 25⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 212412178 301989888 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 5800 (mod 8192): B = 213813010 (mod 301989888), clock 25, endpoint 30477674 + 43046721 z. -/
def route56 : Chain :=
  ⟨⟨213813010, 301989888⟩, 25, [], 25⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 213813010 301989888 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 6005 (mod 8192): B = 221370130 (mod 301989888), clock 25, endpoint 31554893 + 43046721 z. -/
def route57 : Chain :=
  ⟨⟨221370130, 301989888⟩, 25, [], 25⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 221370130 301989888 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 6076 (mod 8192): B = 223987474 (mod 301989888), clock 25, endpoint 31927979 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨223987474, 301989888⟩, 25, [], 25⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 223987474 301989888 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 6210 (mod 8192): B = 228927250 (mod 301989888), clock 25, endpoint 32632112 + 43046721 z. -/
def route59 : Chain :=
  ⟨⟨228927250, 301989888⟩, 25, [], 25⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 228927250 301989888 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 6245 (mod 8192): B = 230217490 (mod 301989888), clock 25, endpoint 32816027 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨230217490, 301989888⟩, 25, [], 25⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230217490 301989888 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 6256 (mod 8192): B = 230622994 (mod 301989888), clock 25, endpoint 98621489 + 129140163 z. -/
def route61 : Chain :=
  ⟨⟨230622994, 301989888⟩, 25, [], 25⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 230622994 301989888 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 6448 (mod 8192): B = 237700882 (mod 301989888), clock 25, endpoint 11294246 + 14348907 z. -/
def route62 : Chain :=
  ⟨⟨237700882, 301989888⟩, 25, [], 25⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 237700882 301989888 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 6603 (mod 8192): B = 243414802 (mod 301989888), clock 25, endpoint 11565740 + 14348907 z. -/
def route63 : Chain :=
  ⟨⟨243414802, 301989888⟩, 25, [], 25⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 243414802 301989888 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 6804 (mod 8192): B = 250824466 (mod 301989888), clock 25, endpoint 35753420 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨250824466, 301989888⟩, 25, [], 25⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 250824466 301989888 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 7009 (mod 8192): B = 258381586 (mod 301989888), clock 25, endpoint 36830639 + 43046721 z. -/
def route65 : Chain :=
  ⟨⟨258381586, 301989888⟩, 25, [], 25⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 258381586 301989888 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 7051 (mod 8192): B = 259929874 (mod 301989888), clock 25, endpoint 37051337 + 43046721 z. -/
def route66 : Chain :=
  ⟨⟨259929874, 301989888⟩, 25, [], 25⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 259929874 301989888 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 7053 (mod 8192): B = 260003602 (mod 301989888), clock 25, endpoint 37061846 + 43046721 z. -/
def route67 : Chain :=
  ⟨⟨260003602, 301989888⟩, 25, [], 25⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260003602 301989888 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 7072 (mod 8192): B = 260704018 (mod 301989888), clock 25, endpoint 334455176 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨260704018, 301989888⟩, 25, [], 25⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 260704018 301989888 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 7092 (mod 8192): B = 261441298 (mod 301989888), clock 25, endpoint 12422261 + 14348907 z. -/
def route69 : Chain :=
  ⟨⟨261441298, 301989888⟩, 25, [], 25⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 261441298 301989888 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 7214 (mod 8192): B = 265938706 (mod 301989888), clock 25, endpoint 37907858 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨265938706, 301989888⟩, 25, [], 25⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 265938706 301989888 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 7218 (mod 8192): B = 266086162 (mod 301989888), clock 25, endpoint 12642959 + 14348907 z. -/
def route71 : Chain :=
  ⟨⟨266086162, 301989888⟩, 25, [], 25⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 266086162 301989888 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 7254 (mod 8192): B = 267413266 (mod 301989888), clock 25, endpoint 4235339 + 4782969 z. -/
def route72 : Chain :=
  ⟨⟨267413266, 301989888⟩, 25, [], 25⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 267413266 301989888 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 7289 (mod 8192): B = 268703506 (mod 301989888), clock 25, endpoint 12767321 + 14348907 z. -/
def route73 : Chain :=
  ⟨⟨268703506, 301989888⟩, 25, [], 25⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 268703506 301989888 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 7383 (mod 8192): B = 272168722 (mod 301989888), clock 25, endpoint 38795906 + 43046721 z. -/
def route74 : Chain :=
  ⟨⟨272168722, 301989888⟩, 25, [], 25⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 272168722 301989888 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 7510 (mod 8192): B = 276850450 (mod 301989888), clock 25, endpoint 13154420 + 14348907 z. -/
def route75 : Chain :=
  ⟨⟨276850450, 301989888⟩, 25, [], 25⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 276850450 301989888 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 7624 (mod 8192): B = 281052946 (mod 301989888), clock 25, endpoint 40062296 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨281052946, 301989888⟩, 25, [], 25⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 281052946 301989888 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 7666 (mod 8192): B = 282601234 (mod 301989888), clock 25, endpoint 40282994 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨282601234, 301989888⟩, 25, [], 25⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 282601234 301989888 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 7793 (mod 8192): B = 287282962 (mod 301989888), clock 25, endpoint 40950344 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨287282962, 301989888⟩, 25, [], 25⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 287282962 301989888 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 7900 (mod 8192): B = 291227410 (mod 301989888), clock 25, endpoint 41512601 + 43046721 z. -/
def route79 : Chain :=
  ⟨⟨291227410, 301989888⟩, 25, [], 25⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 291227410 301989888 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 7946 (mod 8192): B = 292923154 (mod 301989888), clock 25, endpoint 13918106 + 14348907 z. -/
def route80 : Chain :=
  ⟨⟨292923154, 301989888⟩, 25, [], 25⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 292923154 301989888 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 7973 (mod 8192): B = 293918482 (mod 301989888), clock 25, endpoint 125688584 + 129140163 z. -/
def route81 : Chain :=
  ⟨⟨293918482, 301989888⟩, 25, [], 25⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 293918482 301989888 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 8034 (mod 8192): B = 296167186 (mod 301989888), clock 25, endpoint 42216734 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨296167186, 301989888⟩, 25, [], 25⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 296167186 301989888 :=
  path (face J) hinv route82 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6Depth13
