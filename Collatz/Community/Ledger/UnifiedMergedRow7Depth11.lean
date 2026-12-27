import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7) depth 11: twenty-seven merged classes

Row (2,7) is `B = 57106 + 73728 n` (mali's V J map n-70e7a5cbda).
Depth <= 10 merged classes were formalized separately
(UnifiedMergedRow7, UnifiedMergedRow7Deep); these are the minimal
equal-clock merged classes at depth 11: n = 37 mod 2048, n = 47 mod 2048, n = 105 mod 2048, n = 106 mod 2048, n = 108 mod 2048, n = 176 mod 2048, n = 252 mod 2048, n = 316 mod 2048, n = 381 mod 2048, n = 402 mod 2048, n = 519 mod 2048, n = 586 mod 2048, n = 721 mod 2048, n = 735 mod 2048, n = 865 mod 2048, n = 1139 mod 2048, n = 1201 mod 2048, n = 1342 mod 2048, n = 1348 mod 2048, n = 1381 mod 2048, n = 1480 mod 2048, n = 1517 mod 2048, n = 1544 mod 2048, n = 1655 mod 2048, n = 1722 mod 2048, n = 1752 mod 2048, n = 2019 mod 2048.
Arms `B` and `9B-1` meet at equal clock 24, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 27/2048 of row parameter,
pairwise disjoint, disjoint from depth <= 10 classes and from mali's
largest paid row-7 class `n = 28 (mod 64)` (none is a largest
subclass). No completeness claim vs mali splitting; ternary overlap
not computed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7Depth11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 37 (mod 2048): B = 2785042 (mod 150994944), clock 24, endpoint 793982 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨2785042, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785042 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 47 (mod 2048): B = 3522322 (mod 150994944), clock 24, endpoint 111575 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨3522322, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3522322 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 105 (mod 2048): B = 7798546 (mod 150994944), clock 24, endpoint 6669803 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨7798546, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7798546 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 106 (mod 2048): B = 7872274 (mod 150994944), clock 24, endpoint 2244287 + 43046721 z. -/
def route3 : Chain :=
  ⟨⟨7872274, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7872274 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 108 (mod 2048): B = 8019730 (mod 150994944), clock 24, endpoint 2286326 + 43046721 z. -/
def route4 : Chain :=
  ⟨⟨8019730, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8019730 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 176 (mod 2048): B = 13033234 (mod 150994944), clock 24, endpoint 1238537 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨13033234, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13033234 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 252 (mod 2048): B = 18636562 (mod 150994944), clock 24, endpoint 590339 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨18636562, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18636562 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 316 (mod 2048): B = 23355154 (mod 150994944), clock 24, endpoint 2219420 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨23355154, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23355154 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 381 (mod 2048): B = 28147474 (mod 150994944), clock 24, endpoint 2674829 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨28147474, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28147474 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 402 (mod 2048): B = 29695762 (mod 150994944), clock 24, endpoint 2821961 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨29695762, 150994944⟩, 24, [], 24⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29695762 150994944 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 519 (mod 2048): B = 38321938 (mod 150994944), clock 24, endpoint 3641699 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨38321938, 150994944⟩, 24, [], 24⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38321938 150994944 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 586 (mod 2048): B = 43261714 (mod 150994944), clock 24, endpoint 4111121 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨43261714, 150994944⟩, 24, [], 24⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43261714 150994944 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 721 (mod 2048): B = 53214994 (mod 150994944), clock 24, endpoint 15170915 + 43046721 z. -/
def route12 : Chain :=
  ⟨⟨53214994, 150994944⟩, 24, [], 24⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53214994 150994944 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 735 (mod 2048): B = 54247186 (mod 150994944), clock 24, endpoint 1718354 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨54247186, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54247186 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 865 (mod 2048): B = 63831826 (mod 150994944), clock 24, endpoint 2021960 + 4782969 z. -/
def route14 : Chain :=
  ⟨⟨63831826, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63831826 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 1139 (mod 2048): B = 84033298 (mod 150994944), clock 24, endpoint 2661869 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨84033298, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84033298 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1201 (mod 2048): B = 88604434 (mod 150994944), clock 24, endpoint 8419997 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨88604434, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88604434 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1342 (mod 2048): B = 99000082 (mod 150994944), clock 24, endpoint 3135962 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨99000082, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99000082 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1348 (mod 2048): B = 99442450 (mod 150994944), clock 24, endpoint 3149975 + 4782969 z. -/
def route18 : Chain :=
  ⟨⟨99442450, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99442450 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 1381 (mod 2048): B = 101875474 (mod 150994944), clock 24, endpoint 9681131 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨101875474, 150994944⟩, 24, [], 24⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101875474 150994944 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 1480 (mod 2048): B = 109174546 (mod 150994944), clock 24, endpoint 3458252 + 4782969 z. -/
def route20 : Chain :=
  ⟨⟨109174546, 150994944⟩, 24, [], 24⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109174546 150994944 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 1517 (mod 2048): B = 111902482 (mod 150994944), clock 24, endpoint 10633988 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨111902482, 150994944⟩, 24, [], 24⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111902482 150994944 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 1544 (mod 2048): B = 113893138 (mod 150994944), clock 24, endpoint 10823159 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨113893138, 150994944⟩, 24, [], 24⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113893138 150994944 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 1655 (mod 2048): B = 122076946 (mod 150994944), clock 24, endpoint 11600858 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨122076946, 150994944⟩, 24, [], 24⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122076946 150994944 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 1722 (mod 2048): B = 127016722 (mod 150994944), clock 24, endpoint 12070280 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨127016722, 150994944⟩, 24, [], 24⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127016722 150994944 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 1752 (mod 2048): B = 129228562 (mod 150994944), clock 24, endpoint 4093490 + 4782969 z. -/
def route25 : Chain :=
  ⟨⟨129228562, 150994944⟩, 24, [], 24⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 129228562 150994944 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 2019 (mod 2048): B = 148913938 (mod 150994944), clock 24, endpoint 14151152 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨148913938, 150994944⟩, 24, [], 24⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148913938 150994944 :=
  path (face J) hinv route26 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7Depth11
