import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified ternary lines on row (2,7)

Formalizes the two exact face-price helper paths of n-0d1ff9b238:
row (2,7) `B = 57106 + 73728t` at `t = 534 (mod 729)` and at
`t = 306 (mod 2187)`, each at every Unified rank
`WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
Two whole ternary progressions only (1/729 and 1/2187 of the row
parameter): no whole row is closed, neither callback is discharged,
and Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. -/

namespace CollatzConjecture.UnifiedTernaryRow7
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,7), `t = 534 + 729z`: buyer `39427858 + 53747712z`. -/
def route7r534 : Chain :=
  ⟨⟨39427858, 53747712⟩, 13,
    [⟨⟨5192146, 7077888⟩, true, 18, 18⟩,
     ⟨⟨27691444, 37748736⟩, false, 22, 22⟩], 13⟩

theorem row7r534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39427858 53747712 :=
  path (face J) hinv route7r534 (by decide +kernel)

/-- Row (2,7), `t = 306 + 2187z`: buyer `22617874 + 161243136z`. -/
def route7r306 : Chain :=
  ⟨⟨22617874, 161243136⟩, 13,
    [⟨⟨3971314, 28311552⟩, true, 20, 20⟩,
     ⟨⟨21180340, 150994944⟩, false, 24, 24⟩], 13⟩

theorem row7r306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22617874 161243136 :=
  path (face J) hinv route7r306 (by decide +kernel)

end CollatzConjecture.UnifiedTernaryRow7
