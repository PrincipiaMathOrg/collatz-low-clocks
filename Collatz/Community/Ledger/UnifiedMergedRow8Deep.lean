import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,8) deep: twenty merged classes at depths 10-11

Row (2,8) is `B = 20242 + 147456 n` (mali's V J map n-70e7a5cbda).
Each class is `n = r (mod 2^d)`, d=10 or 11, arms `B` and `9B-1` meet
at equal clock d+14, no helpers, empty-hop chain pays at Unified rank
`WalletUnifiedResidual.V J` via anton's `WalletBottomFork.path`/`face`.
Together 27/2048 of row parameter, pairwise disjoint, disjoint from
depth<=9 classes formalized separately (including vadymshvydun's landed
depth-2 class). No completeness claim vs mali splitting; ternary overlap
not computed. Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow8Deep
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 7 (mod 1024): B = 1052434 (mod 150994944), clock 24, endpoint 33338 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨1052434, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1052434 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 10 (mod 1024): B = 1494802 (mod 150994944), clock 24, endpoint 47351 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨1494802, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1494802 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 14 (mod 1024): B = 2084626 (mod 150994944), clock 24, endpoint 66035 + 4782969 z. -/
def route2 : Chain :=
  ⟨⟨2084626, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2084626 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 411 (mod 1024): B = 60624658 (mod 150994944), clock 24, endpoint 155549828 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨60624658, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60624658 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 485 (mod 1024): B = 71536402 (mod 150994944), clock 24, endpoint 2266013 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨71536402, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71536402 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 829 (mod 1024): B = 122261266 (mod 150994944), clock 24, endpoint 3872792 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨122261266, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122261266 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 942 (mod 1024): B = 138923794 (mod 150994944), clock 24, endpoint 1466867 + 1594323 z. -/
def route6 : Chain :=
  ⟨⟨138923794, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138923794 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 61 (mod 2048): B = 9015058 (mod 301989888), clock 25, endpoint 428348 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨9015058, 301989888⟩, 25, [], 25⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9015058 301989888 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 202 (mod 2048): B = 29806354 (mod 301989888), clock 25, endpoint 472079 + 4782969 z. -/
def route8 : Chain :=
  ⟨⟨29806354, 301989888⟩, 25, [], 25⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29806354 301989888 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 266 (mod 2048): B = 39243538 (mod 301989888), clock 25, endpoint 1864640 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨39243538, 301989888⟩, 25, [], 25⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39243538 301989888 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 270 (mod 2048): B = 39833362 (mod 301989888), clock 25, endpoint 1892666 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨39833362, 301989888⟩, 25, [], 25⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39833362 301989888 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 375 (mod 2048): B = 55316242 (mod 301989888), clock 25, endpoint 2628326 + 14348907 z. -/
def route11 : Chain :=
  ⟨⟨55316242, 301989888⟩, 25, [], 25⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55316242 301989888 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 474 (mod 2048): B = 69914386 (mod 301989888), clock 25, endpoint 1107317 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨69914386, 301989888⟩, 25, [], 25⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69914386 301989888 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 702 (mod 2048): B = 103534354 (mod 301989888), clock 25, endpoint 546599 + 1594323 z. -/
def route13 : Chain :=
  ⟨⟨103534354, 301989888⟩, 25, [], 25⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103534354 301989888 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 739 (mod 2048): B = 108990226 (mod 301989888), clock 25, endpoint 5178620 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨108990226, 301989888⟩, 25, [], 25⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108990226 301989888 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 741 (mod 2048): B = 109285138 (mod 301989888), clock 25, endpoint 5192633 + 14348907 z. -/
def route15 : Chain :=
  ⟨⟨109285138, 301989888⟩, 25, [], 25⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109285138 301989888 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 1287 (mod 2048): B = 189796114 (mod 301989888), clock 25, endpoint 9018074 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨189796114, 301989888⟩, 25, [], 25⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 189796114 301989888 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 1691 (mod 2048): B = 249368338 (mod 301989888), clock 25, endpoint 959738159 + 1162261467 z. -/
def route17 : Chain :=
  ⟨⟨249368338, 301989888⟩, 25, [], 25⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 249368338 301989888 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 1710 (mod 2048): B = 252170002 (mod 301989888), clock 25, endpoint 3993914 + 4782969 z. -/
def route18 : Chain :=
  ⟨⟨252170002, 301989888⟩, 25, [], 25⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 252170002 301989888 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 2045 (mod 2048): B = 301567762 (mod 301989888), clock 25, endpoint 4776284 + 4782969 z. -/
def route19 : Chain :=
  ⟨⟨301567762, 301989888⟩, 25, [], 25⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 301567762 301989888 :=
  path (face J) hinv route19 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow8Deep
