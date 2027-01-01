import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary lines on row (2,8): mod 729 and mod 2187

Formalizes the exact face-price Bottom-helper paths of n-71f513bedb:
row (2,8), `B = 20242 + 147456t` (mali's V(J) map n-70e7a5cbda),
at `t = 85, 282 (mod 729)` and the eight further classes
`t = 615, 700, 728, 762, 942, 1232, 1607, 1704 (mod 2187)`
(the six mod-2187 lifts of the mod-729 classes are not repeated),
each at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face`. Ten whole ternary
progressions only (2 of size 1/729 and 8 of size 1/2187 of the row
parameter; overlap with vadymshvydun's landed largest binary class
`n = 0 mod 4` and other binary classes not netted out): no whole
row is closed, neither callback is discharged, and Collatz itself
remains open. Unified Height-1 alone would not prove Collatz;
other Bottom floors remain. -/

namespace CollatzConjecture.UnifiedTernaryRow8
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,8), `t = 85 + 729z`: buyer `12554002 + 107495424z`. -/
def route8m729r85 : Chain :=
  ⟨⟨12554002, 107495424⟩, 14,
    [⟨⟨1653202, 14155776⟩, true, 19, 19⟩,
     ⟨⟨8817076, 75497472⟩, false, 23, 23⟩], 14⟩

theorem row8m729r85_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12554002 107495424 :=
  path (face J) hinv route8m729r85 (by decide +kernel)

/-- Row (2,8), `t = 282 + 729z`: buyer `41602834 + 107495424z`. -/
def route8m729r282 : Chain :=
  ⟨⟨41602834, 107495424⟩, 14,
    [⟨⟨36980299, 95551488⟩, true, 17, 17⟩,
     ⟨⟨29218996, 75497472⟩, false, 23, 23⟩], 14⟩

theorem row8m729r282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41602834 107495424 :=
  path (face J) hinv route8m729r282 (by decide +kernel)

/-- Row (2,8), `t = 615 + 2187z`: buyer `90705682 + 322486272z`. -/
def route8m2187r615 : Chain :=
  ⟨⟨90705682, 322486272⟩, 14,
    [⟨⟨80627275, 286654464⟩, true, 17, 17⟩,
     ⟨⟨84940660, 301989888⟩, false, 25, 25⟩], 14⟩

theorem row8m2187r615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90705682 322486272 :=
  path (face J) hinv route8m2187r615 (by decide +kernel)

/-- Row (2,8), `t = 700 + 2187z`: buyer `103239442 + 322486272z`. -/
def route8m2187r700 : Chain :=
  ⟨⟨103239442, 322486272⟩, 14,
    [⟨⟨18127090, 56623104⟩, true, 21, 21⟩,
     ⟨⟨96677812, 301989888⟩, false, 25, 25⟩], 14⟩

theorem row8m2187r700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103239442 322486272 :=
  path (face J) hinv route8m2187r700 (by decide +kernel)

/-- Row (2,8), `t = 728 + 2187z`: buyer `107368210 + 322486272z`. -/
def route8m2187r728 : Chain :=
  ⟨⟨107368210, 322486272⟩, 14,
    [⟨⟨50272084, 150994944⟩, true, 24, 24⟩,
     ⟨⟨21208852, 63700992⟩, false, 18, 18⟩,
     ⟨⟨50272075, 150994944⟩, false, 24, 24⟩,
     ⟨⟨1988299, 5971968⟩, true, 13, 13⟩,
     ⟨⟨56556091, 169869312⟩, false, 21, 21⟩], 14⟩

theorem row8m2187r728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107368210 322486272 :=
  path (face J) hinv route8m2187r728 (by decide +kernel)

/-- Row (2,8), `t = 762 + 2187z`: buyer `112381714 + 322486272z`. -/
def route8m2187r762 : Chain :=
  ⟨⟨112381714, 322486272⟩, 14,
    [⟨⟨105239026, 301989888⟩, true, 25, 25⟩,
     ⟨⟨26309755, 75497472⟩, false, 23, 23⟩], 14⟩

theorem row8m2187r762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112381714 322486272 :=
  path (face J) hinv route8m2187r762 (by decide +kernel)

/-- Row (2,8), `t = 942 + 2187z`: buyer `138923794 + 322486272z`. -/
def route8m2187r942 : Chain :=
  ⟨⟨138923794, 322486272⟩, 14,
    [⟨⟨130094164, 301989888⟩, true, 25, 25⟩,
     ⟨⟨54883540, 127401984⟩, false, 19, 19⟩,
     ⟨⟨24392683, 56623104⟩, false, 21, 21⟩,
     ⟨⟨130094155, 301989888⟩, false, 25, 25⟩], 14⟩

theorem row8m2187r942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138923794 322486272 :=
  path (face J) hinv route8m2187r942 (by decide +kernel)

/-- Row (2,8), `t = 1232 + 2187z`: buyer `181686034 + 322486272z`. -/
def route8m2187r1232 : Chain :=
  ⟨⟨181686034, 322486272⟩, 14,
    [⟨⟨95702932, 169869312⟩, true, 21, 21⟩,
     ⟨⟨170138539, 301989888⟩, false, 25, 25⟩], 14⟩

theorem row8m2187r1232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181686034 322486272 :=
  path (face J) hinv route8m2187r1232 (by decide +kernel)

/-- Row (2,8), `t = 1607 + 2187z`: buyer `236982034 + 322486272z`. -/
def route8m2187r1607 : Chain :=
  ⟨⟨236982034, 322486272⟩, 14,
    [⟨⟨221920075, 301989888⟩, true, 25, 25⟩,
     ⟨⟨166440052, 226492416⟩, false, 23, 23⟩], 14⟩

theorem row8m2187r1607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236982034 322486272 :=
  path (face J) hinv route8m2187r1607 (by decide +kernel)

/-- Row (2,8), `t = 1704 + 2187z`: buyer `251285266 + 322486272z`. -/
def route8m2187r1704 : Chain :=
  ⟨⟨251285266, 322486272⟩, 14,
    [⟨⟨223364683, 286654464⟩, true, 17, 17⟩,
     ⟨⟨235314226, 301989888⟩, false, 25, 25⟩], 14⟩

theorem row8m2187r1704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251285266 322486272 :=
  path (face J) hinv route8m2187r1704 (by decide +kernel)

end CollatzConjecture.UnifiedTernaryRow8
