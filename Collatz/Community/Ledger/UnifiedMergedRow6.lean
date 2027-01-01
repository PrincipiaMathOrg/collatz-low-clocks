import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,6): merged companion class from mali's V J map

Formalizes the merged class `B ≡ 2361106 (mod 4718592)` noted beside
the largest paid class of row (2,6) in mali's computed V J map
n-70e7a5cbda.  The two arms meet at equal clock 19 with no helpers,
so the empty-hop chain pays it at every Unified rank
`WalletUnifiedResidual.V J`.  One residue class only: the rest of
row (2,6), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedMergedRow6
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,6) merged class: `B ≡ 2361106 (mod 4718592)`, arms meet
at clock 19, no helpers. -/
def route6merged : Chain :=
  ⟨⟨2361106, 4718592⟩, 19, [], 19⟩

theorem line6merged (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2361106 4718592 :=
  path (face J) hinv route6merged (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow6
