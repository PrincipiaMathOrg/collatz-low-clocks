import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,4) depth 12: nineteen merged classes

Row (2,4) is `B = 6418 + 9216 n` (mali's V J map n-70e7a5cbda).
Depth <= 11 merged classes were formalized separately
(UnifiedMergedRow4); these are the minimal equal-clock merged
classes at depth 12: n = 194, 282, 303, 393, 466, 549, 809, 897, 989, 1081, 1236, 1566, 1765, 3269, 3453, 3821, 3837, 3874, 3968 (mod 4096).
Arms `B` and `9B-1` meet at equal clock 22, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 19/4096 of row parameter,
pairwise disjoint, disjoint from depth <= 11 classes and from mali's
largest paid row-4 class `n = 239 (mod 256)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow4Depth12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 194 (mod 4096): B = 1794322 (mod 37748736), clock 22, endpoint 227351 + 4782969 z. -/
def route0 : Chain :=
  ⟨⟨1794322, 37748736⟩, 22, [], 22⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1794322 37748736 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 282 (mod 4096): B = 2605330 (mod 37748736), clock 22, endpoint 330110 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨2605330, 37748736⟩, 22, [], 22⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2605330 37748736 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 303 (mod 4096): B = 2798866 (mod 37748736), clock 22, endpoint 39404 + 531441 z. -/
def route2 : Chain :=
  ⟨⟨2798866, 37748736⟩, 22, [], 22⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2798866 37748736 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 393 (mod 4096): B = 3628306 (mod 37748736), clock 22, endpoint 1379180 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨3628306, 37748736⟩, 22, [], 22⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3628306 37748736 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 466 (mod 4096): B = 4301074 (mod 37748736), clock 22, endpoint 544970 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨4301074, 37748736⟩, 22, [], 22⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4301074 37748736 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 549 (mod 4096): B = 5066002 (mod 37748736), clock 22, endpoint 641891 + 4782969 z. -/
def route5 : Chain :=
  ⟨⟨5066002, 37748736⟩, 22, [], 22⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5066002 37748736 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 809 (mod 4096): B = 7462162 (mod 37748736), clock 22, endpoint 945497 + 4782969 z. -/
def route6 : Chain :=
  ⟨⟨7462162, 37748736⟩, 22, [], 22⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7462162 37748736 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 897 (mod 4096): B = 8273170 (mod 37748736), clock 22, endpoint 1048256 + 4782969 z. -/
def route7 : Chain :=
  ⟨⟨8273170, 37748736⟩, 22, [], 22⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8273170 37748736 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 989 (mod 4096): B = 9121042 (mod 37748736), clock 22, endpoint 385229 + 1594323 z. -/
def route8 : Chain :=
  ⟨⟨9121042, 37748736⟩, 22, [], 22⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9121042 37748736 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 1081 (mod 4096): B = 9968914 (mod 37748736), clock 22, endpoint 1263116 + 4782969 z. -/
def route9 : Chain :=
  ⟨⟨9968914, 37748736⟩, 22, [], 22⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9968914 37748736 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 1236 (mod 4096): B = 11397394 (mod 37748736), clock 22, endpoint 1444112 + 4782969 z. -/
def route10 : Chain :=
  ⟨⟨11397394, 37748736⟩, 22, [], 22⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11397394 37748736 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 1566 (mod 4096): B = 14438674 (mod 37748736), clock 22, endpoint 1829459 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨14438674, 37748736⟩, 22, [], 22⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14438674 37748736 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 1765 (mod 4096): B = 16272658 (mod 37748736), clock 22, endpoint 6185504 + 14348907 z. -/
def route12 : Chain :=
  ⟨⟨16272658, 37748736⟩, 22, [], 22⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16272658 37748736 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3269 (mod 4096): B = 30133522 (mod 37748736), clock 22, endpoint 3818081 + 4782969 z. -/
def route13 : Chain :=
  ⟨⟨30133522, 37748736⟩, 22, [], 22⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30133522 37748736 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 3453 (mod 4096): B = 31829266 (mod 37748736), clock 22, endpoint 1344314 + 1594323 z. -/
def route14 : Chain :=
  ⟨⟨31829266, 37748736⟩, 22, [], 22⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31829266 37748736 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 3821 (mod 4096): B = 35220754 (mod 37748736), clock 22, endpoint 4462661 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨35220754, 37748736⟩, 22, [], 22⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35220754 37748736 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 3837 (mod 4096): B = 35368210 (mod 37748736), clock 22, endpoint 4481345 + 4782969 z. -/
def route16 : Chain :=
  ⟨⟨35368210, 37748736⟩, 22, [], 22⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35368210 37748736 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 3874 (mod 4096): B = 35709202 (mod 37748736), clock 22, endpoint 13573649 + 14348907 z. -/
def route17 : Chain :=
  ⟨⟨35709202, 37748736⟩, 22, [], 22⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35709202 37748736 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 3968 (mod 4096): B = 36575506 (mod 37748736), clock 22, endpoint 4634315 + 4782969 z. -/
def route18 : Chain :=
  ⟨⟨36575506, 37748736⟩, 22, [], 22⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36575506 37748736 :=
  path (face J) hinv route18 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow4Depth12
