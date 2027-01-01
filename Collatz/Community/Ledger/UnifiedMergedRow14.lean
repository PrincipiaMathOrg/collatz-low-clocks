import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,14): three merged classes at depth at most 11

Row (2,14) is `B = 1863442 + 9437184 n` (mali's V J map
n-70e7a5cbda, which counts 0 merged leaves at depth 6 under his
splitting). Each class below is a whole residue class
`n = r (mod 2048)` whose two arms `B` and `9B - 1` meet at equal
clock 31 with no helpers, so the empty-hop chain pays it at every
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together they are 3/2048 of the
row parameter, pairwise disjoint. Identification is by exact
recomputation here; the minimality scan in verify.py finds exactly
five minimal equal-clock classes at depth at most 11, of which two
(`n = 757 (mod 1024)` and `n = 1525 (mod 2048)`) are subclasses of
mali's largest paid row-(2,14) class `n = 5 (mod 16)`, already
formalized separately, and are excluded to avoid duplication. No
completeness claim is made beyond that scan. Three residue classes
only: the rest of row (2,14), both callbacks, and Collatz itself
remain open. -/

namespace CollatzConjecture.UnifiedMergedRow14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 942 (mod 2048): B = 8891690770 (mod 19327352832), arms meet at
clock 31, endpoint 59411882 + 129140163 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨8891690770, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8891690770 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 1650 (mod 2048): B = 15573217042 (mod 19327352832), arms meet at
clock 31, endpoint 104056040 + 129140163 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨15573217042, 19327352832⟩, 31, [], 31⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15573217042 19327352832 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 2025 (mod 2048): B = 19112161042 (mod 19327352832), arms meet at
clock 31, endpoint 42567437 + 43046721 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨19112161042, 19327352832⟩, 31, [], 31⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19112161042 19327352832 :=
  path (face J) hinv route2 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow14
