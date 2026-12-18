import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,10): nine merged classes at depth at most 8

Row (2,10) is `B = 388882 + 589824 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 2^d)`,
`5 <= d <= 8`, whose two arms `B` and `9B - 1` meet at equal clock
`d + 16` with no helpers, so the empty-hop chain pays it at every
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 22/256 of the
row parameter, pairwise disjoint. Identification is by exact
recomputation here; no completeness claim is made against mali's
splitting. The tenth minimal class at this depth, `n = 1 (mod 256)`
(`B = 978706 (mod 150994944)`), is excluded: it is mali's largest
paid row-(2,10) class, already formalized separately with helpers.
Nine residue classes only: the rest of row (2,10), both callbacks,
and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow10
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 9 (mod 32): B = 5697298 (mod 18874368), arms meet at
clock 21, endpoint 160418 + 531441 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨5697298, 18874368⟩, 21, [], 21⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5697298 18874368 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 49 (mod 64): B = 29290258 (mod 37748736), arms meet at
clock 22, endpoint 1237079 + 1594323 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨29290258, 37748736⟩, 22, [], 22⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29290258 37748736 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 8 (mod 128): B = 5107474 (mod 75497472), arms meet at
clock 23, endpoint 107858 + 1594323 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨5107474, 75497472⟩, 23, [], 23⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5107474 75497472 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 85 (mod 128): B = 50523922 (mod 75497472), arms meet at
clock 23, endpoint 1066943 + 1594323 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨50523922, 75497472⟩, 23, [], 23⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50523922 75497472 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 97 (mod 128): B = 57601810 (mod 75497472), arms meet at
clock 23, endpoint 3649232 + 4782969 z, no helpers. -/
def route4 : Chain :=
  ⟨⟨57601810, 75497472⟩, 23, [], 23⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57601810 75497472 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 55 (mod 256): B = 32829202 (mod 150994944), arms meet at
clock 24, endpoint 346637 + 1594323 z, no helpers. -/
def route5 : Chain :=
  ⟨⟨32829202, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32829202 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 146 (mod 256): B = 86503186 (mod 150994944), arms meet at
clock 24, endpoint 2740106 + 4782969 z, no helpers. -/
def route6 : Chain :=
  ⟨⟨86503186, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86503186 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 181 (mod 256): B = 107147026 (mod 150994944), arms meet at
clock 24, endpoint 3394028 + 4782969 z, no helpers. -/
def route7 : Chain :=
  ⟨⟨107147026, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107147026 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 232 (mod 256): B = 137228050 (mod 150994944), arms meet at
clock 24, endpoint 4346885 + 4782969 z, no helpers. -/
def route8 : Chain :=
  ⟨⟨137228050, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137228050 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow10
