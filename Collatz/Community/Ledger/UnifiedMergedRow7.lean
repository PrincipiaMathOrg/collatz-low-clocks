import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,7): a merged class at every V J rank

Row (2,7) is `B = 57106 + 73728 n`.  Mali's computed V J map
n-70e7a5cbda counts 22 merged classes on this row; the subclass
`n ≡ 57 (mod 64)`, i.e. `B ≡ 4259602 (mod 4718592)`, is one of
them: the two arms `B` and `9B - 1` meet at equal clock 19 with
no helpers, endpoint `479747 + 531441 z`.  The empty-hop chain
therefore pays it at every Unified rank `WalletUnifiedResidual.V J`
via anton's `WalletBottomFork.path`/`face`.  It is disjoint from
mali's largest paid row-(2,7) class `2121490 mod 4718592`
(formalized separately).  One residue class only: the rest of
row (2,7), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow7
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,7) merged class: `B ≡ 4259602 (mod 4718592)`, arms meet
at clock 19, no helpers. -/
def route7merged : Chain :=
  ⟨⟨4259602, 4718592⟩, 19, [], 19⟩

theorem line7merged (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4259602 4718592 :=
  path (face J) hinv route7merged (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow7
