import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3) depth 13: sixteen merged classes

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Depth <= 12 merged classes were formalized separately
(UnifiedMergedRow3, UnifiedMergedRow3Depth12); these are the minimal
equal-clock merged classes at depth 13: n = 196 mod 8192, n = 847 mod 8192, n = 1303 mod 8192, n = 2135 mod 8192, n = 2311 mod 8192, n = 2897 mod 8192, n = 2961 mod 8192, n = 3239 mod 8192, n = 3307 mod 8192, n = 4039 mod 8192, n = 4127 mod 8192, n = 5959 mod 8192, n = 6411 mod 8192, n = 7339 mod 8192, n = 7620 mod 8192, n = 8159 mod 8192.
Arms `B` and `9B-1` meet at equal clock 22, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 16/8192 of row parameter,
pairwise disjoint, disjoint from depth <= 12 classes and from mali's
largest paid row-3 class `n = 499 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3Depth13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 196 (mod 8192): B = 907282 (mod 37748736), clock 22, endpoint 114959 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨907282, 37748736⟩, 22, [], 22⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 907282 37748736 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 847 (mod 8192): B = 3907090 (mod 37748736), clock 22, endpoint 165017 + 1594323 z. -/
def route1 : Chain :=
  ⟨⟨3907090, 37748736⟩, 22, [], 22⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3907090 37748736 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1303 (mod 8192): B = 6008338 (mod 37748736), clock 22, endpoint 2283869 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨6008338, 37748736⟩, 22, [], 22⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6008338 37748736 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 2135 (mod 8192): B = 9842194 (mod 37748736), clock 22, endpoint 1247060 + 4782969 z. -/
def route3 : Chain :=
  ⟨⟨9842194, 37748736⟩, 22, [], 22⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9842194 37748736 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2311 (mod 8192): B = 10653202 (mod 37748736), clock 22, endpoint 1349819 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨10653202, 37748736⟩, 22, [], 22⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10653202 37748736 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2897 (mod 8192): B = 13353490 (mod 37748736), clock 22, endpoint 563987 + 1594323 z. -/
def route5 : Chain :=
  ⟨⟨13353490, 37748736⟩, 22, [], 22⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13353490 37748736 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2961 (mod 8192): B = 13648402 (mod 37748736), clock 22, endpoint 576443 + 1594323 z. -/
def route6 : Chain :=
  ⟨⟨13648402, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13648402 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3239 (mod 8192): B = 14929426 (mod 37748736), clock 22, endpoint 1891640 + 4782969 z. -/
def route7 : Chain :=
  ⟨⟨14929426, 37748736⟩, 22, [], 22⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14929426 37748736 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3307 (mod 8192): B = 15242770 (mod 37748736), clock 22, endpoint 643781 + 1594323 z. -/
def route8 : Chain :=
  ⟨⟨15242770, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15242770 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4039 (mod 8192): B = 18615826 (mod 37748736), clock 22, endpoint 7076180 + 14348907 z. -/
def route9 : Chain :=
  ⟨⟨18615826, 37748736⟩, 22, [], 22⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18615826 37748736 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4127 (mod 8192): B = 19021330 (mod 37748736), clock 22, endpoint 803369 + 1594323 z. -/
def route10 : Chain :=
  ⟨⟨19021330, 37748736⟩, 22, [], 22⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19021330 37748736 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5959 (mod 8192): B = 27463186 (mod 37748736), clock 22, endpoint 3479735 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨27463186, 37748736⟩, 22, [], 22⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 27463186 37748736 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 6411 (mod 8192): B = 29546002 (mod 37748736), clock 22, endpoint 3743639 + 4782969 z. -/
def route12 : Chain :=
  ⟨⟨29546002, 37748736⟩, 22, [], 22⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29546002 37748736 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 7339 (mod 8192): B = 33822226 (mod 37748736), clock 22, endpoint 4285460 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨33822226, 37748736⟩, 22, [], 22⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33822226 37748736 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 7620 (mod 8192): B = 35117074 (mod 37748736), clock 22, endpoint 1483175 + 1594323 z. -/
def route14 : Chain :=
  ⟨⟨35117074, 37748736⟩, 22, [], 22⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35117074 37748736 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 8159 (mod 8192): B = 37600786 (mod 37748736), clock 22, endpoint 4764224 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨37600786, 37748736⟩, 22, [], 22⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37600786 37748736 :=
  path (face J) hinv route15 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3Depth13
