import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified ternary mod-81 lines on rows (2,11), (2,15)

Formalizes the five exact face-price helper paths of n-8189e5b58d:
row (2,11) at `t = 8, 35, 62, 71 (mod 81)` (first three union to
`t = 8 (mod 27)`) and row (2,15) at `t = 20 (mod 81)`, each at
every Unified rank `WalletUnifiedResidual.V J`. Five whole ternary
progressions only: no whole row is closed, neither callback is
discharged, and Collatz itself remains open. Unified Height-1 alone
would not prove Collatz; other Bottom floors remain. -/

namespace CollatzConjecture.UnifiedTernary81Rows1115
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,11), `t = 8 + 81z`: buyer `9531154 + 95551488z`. -/
def route11r8 : Chain :=
  ⟨⟨9531154, 95551488⟩, 17,
    [⟨⟨794260, 7962624⟩, true, 15, 15⟩,
     ⟨⟨264754, 2654208⟩, false, 15, 15⟩,
     ⟨⟨3765394, 37748736⟩, true, 22, 22⟩,
     ⟨⟨2118034, 21233664⟩, false, 18, 18⟩], 17⟩

theorem row11r8_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9531154 95551488 :=
  path (face J) hinv route11r8 (by decide +kernel)

/-- Row (2,11), `t = 35 + 81z`: buyer `41381650 + 95551488z`. -/
def route11r35 : Chain :=
  ⟨⟨41381650, 95551488⟩, 17,
    [⟨⟨3448468, 7962624⟩, true, 15, 15⟩,
     ⟨⟨4087090, 9437184⟩, true, 20, 20⟩,
     ⟨⟨36783892, 84934656⟩, true, 20, 20⟩,
     ⟨⟨16347988, 37748736⟩, false, 22, 22⟩,
     ⟨⟨1724203, 3981312⟩, true, 14, 14⟩,
     ⟨⟨40411, 93312⟩, true, 7, 7⟩,
     ⟨⟨9195922, 21233664⟩, false, 18, 18⟩], 17⟩

theorem row11r35_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41381650 95551488 :=
  path (face J) hinv route11r35 (by decide +kernel)

/-- Row (2,11), `t = 62 + 81z`: buyer `73232146 + 95551488z`. -/
def route11r62 : Chain :=
  ⟨⟨73232146, 95551488⟩, 17,
    [⟨⟨6102676, 7962624⟩, true, 15, 15⟩,
     ⟨⟨5792788, 7558272⟩, false, 7, 7⟩,
     ⟨⟨21698452, 28311552⟩, true, 20, 20⟩,
     ⟨⟨65095444, 84934656⟩, true, 20, 20⟩,
     ⟨⟨7232788, 9437184⟩, false, 20, 20⟩,
     ⟨⟨5424562, 7077888⟩, true, 18, 18⟩,
     ⟨⟨16273810, 21233664⟩, false, 18, 18⟩], 17⟩

theorem row11r62_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73232146 95551488 :=
  path (face J) hinv route11r62 (by decide +kernel)

/-- Row (2,11), `t = 71 + 81z`: buyer `83848978 + 95551488z`. -/
def route11r71 : Chain :=
  ⟨⟨83848978, 95551488⟩, 17,
    [⟨⟨6987412, 7962624⟩, true, 15, 15⟩,
     ⟨⟨8281387, 9437184⟩, true, 20, 20⟩,
     ⟨⟨33125554, 37748736⟩, false, 22, 22⟩,
     ⟨⟨18633106, 21233664⟩, false, 18, 18⟩], 17⟩

theorem row11r71_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83848978 95551488 :=
  path (face J) hinv route11r71 (by decide +kernel)

/-- Row (2,15), `t = 20 + 81z`: buyer `384069394 + 1528823808z`. -/
def route15r20 : Chain :=
  ⟨⟨384069394, 1528823808⟩, 21,
    [⟨⟨303462235, 1207959552⟩, true, 27, 27⟩], 21⟩

theorem row15r20_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384069394 1528823808 :=
  path (face J) hinv route15r20 (by decide +kernel)

end CollatzConjecture.UnifiedTernary81Rows1115
