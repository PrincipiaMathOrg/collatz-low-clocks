import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,15): largest paid class from mali's V J map

Formalizes the largest paid class of row (2,15) in mali's computed
V J map n-70e7a5cbda, paid by a two-helper Bottom chain at every
Unified rank `WalletUnifiedResidual.V J`.  This is the dyadic class
`B ≡ 44330770 (mod 75497472)` (tile parameter `t ≡ 2 (mod 4)`),
distinct from the B15 ternary lines `t ≡ 1, 2 (mod 9)` formalized
separately: the two progressions overlap only on `t ≡ 2 (mod 36)`,
neither contains the other.  One residue class only: the rest of
row (2,15), both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedLargestRow15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,15): `B ≡ 44330770 (mod 75497472)`, helpers
`37404082 + 63700992z` then `37404091 + 63700992z`. -/
def route15 : Chain :=
  ⟨⟨44330770, 75497472⟩, 23,
    [⟨⟨37404082, 63700992⟩, false, 18, 18⟩,
     ⟨⟨37404091, 63700992⟩, false, 18, 18⟩], 23⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44330770 75497472 :=
  path (face J) hinv route15 (by decide +kernel)

end CollatzConjecture.UnifiedLargestRow15
