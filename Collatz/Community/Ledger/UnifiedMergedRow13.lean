import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,13): one merged class at depth 11

Row (2,13) is `B = 4222738 + 4718592 n` (mali's V J map
n-70e7a5cbda, which counts 0 merged leaves at depth 6 under his
splitting). The class below is the whole residue class
`n = 779 (mod 2048)`, whose two arms `B` and `9B - 1` meet at
equal clock 30 with no helpers, so the empty-hop chain pays it
at every Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. It is 1/2048 of the row
parameter and disjoint from mali's largest paid row-(2,13)
class `n = 23 (mod 32)` (formalized separately).
Identification is by exact recomputation here; the minimality
scan in verify.py finds exactly this one minimal equal-clock
class at depth at most 11, and no completeness claim is made
beyond that scan. One residue class only: the rest of row
(2,13), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 779 (mod 2048): B = 3680005906 (mod 9663676416), arms
meet at clock 30, endpoint 16392539 + 43046721 z, no helpers. -/
def route0 : Chain :=
  ⟨⟨3680005906, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3680005906 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow13
