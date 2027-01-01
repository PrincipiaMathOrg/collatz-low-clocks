import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1): largest paid class from mali's V J map

Formalizes the largest paid class of row (2,1) in mali's computed
V J map n-70e7a5cbda: `B ≡ 139474 (mod 589824)`, paid by the single
Bottom helper `66196 + 279936z` (entered on its lower arm, left on
its upper arm), at every Unified rank `WalletUnifiedResidual.V J`.
This is one residue class of one row only: the rest of row (2,1),
both callbacks, and Collatz itself remain open. -/

namespace CollatzConjecture.UnifiedRow21LargestPaid
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- One-helper chain: buyer endpoint at clock 12 equals helper lower
endpoint at clock 3 (`24824 + 104976z`); helper upper endpoint at
clock 7 equals buyer upper endpoint at clock 16 (`125669 + 531441z`). -/
def route : Chain :=
  ⟨⟨139474, 589824⟩, 12,
    [⟨⟨66196, 279936⟩, false, 3, 7⟩], 16⟩

theorem line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139474 589824 :=
  path (face J) hinv route (by decide +kernel)

end CollatzConjecture.UnifiedRow21LargestPaid
