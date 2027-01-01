import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,12): three merged classes at depth at most 7

Row (2,12) is `B = 683794 + 2359296 n` (mali's V J map
n-70e7a5cbda). Each class below is a whole residue class
`n = r (mod 2^d)`, `d <= 7`, whose two arms `B` and `9B - 1` meet
at equal clock `d + 18` with no helpers, so the empty-hop chain
pays it at every Unified rank `WalletUnifiedResidual.V J` via
anton's `WalletBottomFork.path`/`face`. Together they are 4/128
of the row parameter, pairwise disjoint and disjoint from the
largest paid row-12 class `n = 5 (mod 8)` formalized separately.
Identification is by exact recomputation here; a minimality scan
finds exactly these three minimal equal-clock classes at depth
at most 7 (mali's table counts 1 merged leaf on this row at
D = 7 under his splitting, not reproduced; no completeness claim
against his census). Three residue classes only: the rest of
row (2,12), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 52 (mod 64): B = 123367186 (mod 150994944), arms meet at
clock 24, endpoint 1302608 + 1594323 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨123367186, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123367186 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 36 (mod 128): B = 85618450 (mod 301989888), arms meet at
clock 25, endpoint 1356041 + 4782969 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨85618450, 301989888⟩, 25, [], 25⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85618450 301989888 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 121 (mod 128): B = 286158610 (mod 301989888), arms meet at
clock 25, endpoint 4532231 + 4782969 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨286158610, 301989888⟩, 25, [], 25⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 286158610 301989888 :=
  path (face J) hinv route2 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow12
