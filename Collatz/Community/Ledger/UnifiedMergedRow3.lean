import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,3): four merged classes at depth at most 11

Row (2,3) is `B = 4114 + 4608 n` (mali's V J map n-70e7a5cbda).
Each class below is a whole residue class `n = r (mod 2^d)`,
`d <= 11`, whose two arms `B` and `9B - 1` meet at equal clock
`d + 9` with no helpers, so the empty-hop chain pays it at every
Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`.  Together they are 5/2048 of the
row parameter.  Identification of these classes is by exact
recomputation here; no completeness claim is made (mali's table
counts 6 merged leaves on this row at D = 11 under his splitting,
which is not reproduced).  Four residue classes only: the rest of
row (2,3), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow3
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 199 (mod 1024): B = 921106 (mod 4718592), arms meet at
clock 19, endpoint 103742 + 531441 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨921106, 4718592⟩, 19, [], 19⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 921106 4718592 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 708 (mod 2048): B = 3266578 (mod 9437184), arms meet at
clock 20, endpoint 183953 + 531441 z, no helpers. -/
def route1 : Chain :=
  ⟨⟨3266578, 9437184⟩, 20, [], 20⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3266578 9437184 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 791 (mod 2048): B = 3649042 (mod 9437184), arms meet at
clock 20, endpoint 616472 + 1594323 z, no helpers. -/
def route2 : Chain :=
  ⟨⟨3649042, 9437184⟩, 20, [], 20⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3649042 9437184 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1479 (mod 2048): B = 6819346 (mod 9437184), arms meet at
clock 20, endpoint 1152065 + 1594323 z, no helpers. -/
def route3 : Chain :=
  ⟨⟨6819346, 9437184⟩, 20, [], 20⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6819346 9437184 :=
  path (face J) hinv route3 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow3
