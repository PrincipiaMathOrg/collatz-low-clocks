import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified ternary mod-81 lines on rows (2,12), (2,13), (2,14)

Formalizes the seven exact face-price helper paths of n-9d5dbfb0ca:
row (2,12) at `t ≡ 6, 15, 41 (mod 81)`, row (2,13) at
`t ≡ 27, 40, 63 (mod 81)`, and row (2,14) at `t ≡ 0 (mod 81)`,
each at every Unified rank `WalletUnifiedResidual.V J`.  These are
seven whole ternary progressions only (not lifts of the earlier
mod-27/mod-9 classes): no whole row is closed, neither callback is
discharged, and Collatz itself remains open.  Unified Height-1 alone
would not prove Collatz; other Bottom floors remain. -/

namespace CollatzConjecture.UnifiedTernary81Rows121314
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 6 + 81z`: buyer `14839570 + 191102976z`. -/
def route12r6 : Chain :=
  ⟨⟨14839570, 191102976⟩, 18,
    [⟨⟨412210, 5308416⟩, true, 16, 16⟩,
     ⟨⟨11725300, 150994944⟩, true, 24, 24⟩,
     ⟨⟨4396987, 56623104⟩, true, 21, 21⟩,
     ⟨⟨3297682, 42467328⟩, false, 19, 19⟩], 18⟩

theorem row12r6_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14839570 191102976 :=
  path (face J) hinv route12r6 (by decide +kernel)

/-- Row (2,12), `t = 15 + 81z`: buyer `36073234 + 191102976z`. -/
def route12r15 : Chain :=
  ⟨⟨36073234, 191102976⟩, 18,
    [⟨⟨1002034, 5308416⟩, true, 16, 16⟩,
     ⟨⟨3562795, 18874368⟩, true, 21, 21⟩,
     ⟨⟨14251186, 75497472⟩, false, 23, 23⟩,
     ⟨⟨8016274, 42467328⟩, false, 19, 19⟩], 18⟩

theorem row12r15_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36073234 191102976 :=
  path (face J) hinv route12r15 (by decide +kernel)

/-- Row (2,12), `t = 41 + 81z`: buyer `97414930 + 191102976z`. -/
def route12r41 : Chain :=
  ⟨⟨97414930, 191102976⟩, 18,
    [⟨⟨76969819, 150994944⟩, true, 24, 24⟩], 18⟩

theorem row12r41_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97414930 191102976 :=
  path (face J) hinv route12r41 (by decide +kernel)

/-- Row (2,13), `t = 27 + 81z`: buyer `131624722 + 382205952z`. -/
def route13r27 : Chain :=
  ⟨⟨131624722, 382205952⟩, 19,
    [⟨⟨3656242, 10616832⟩, true, 17, 17⟩,
     ⟨⟨12999979, 37748736⟩, true, 22, 22⟩,
     ⟨⟨51999922, 150994944⟩, false, 24, 24⟩,
     ⟨⟨29249938, 84934656⟩, false, 20, 20⟩], 19⟩

theorem row13r27_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131624722 382205952 :=
  path (face J) hinv route13r27 (by decide +kernel)

/-- Row (2,13), `t = 40 + 81z`: buyer `192966418 + 382205952z`. -/
def route13r40 : Chain :=
  ⟨⟨192966418, 382205952⟩, 19,
    [⟨⟨152467291, 301989888⟩, true, 25, 25⟩], 19⟩

theorem row13r40_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192966418 382205952 :=
  path (face J) hinv route13r40 (by decide +kernel)

/-- Row (2,13), `t = 63 + 81z`: buyer `301494034 + 382205952z`. -/
def route13r63 : Chain :=
  ⟨⟨301494034, 382205952⟩, 19,
    [⟨⟨8374834, 10616832⟩, true, 17, 17⟩,
     ⟨⟨238217716, 301989888⟩, true, 25, 25⟩,
     ⟨⟨89331643, 113246208⟩, true, 22, 22⟩,
     ⟨⟨66998674, 84934656⟩, false, 20, 20⟩], 19⟩

theorem row13r63_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301494034 382205952 :=
  path (face J) hinv route13r63 (by decide +kernel)

/-- Row (2,14), `t = 0 + 81z`: buyer `1863442 + 764411904z`. -/
def route14r0 : Chain :=
  ⟨⟨1863442, 764411904⟩, 20,
    [⟨⟨1472347, 603979776⟩, true, 26, 26⟩], 20⟩

theorem row14r0_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1863442 764411904 :=
  path (face J) hinv route14r0 (by decide +kernel)

end CollatzConjecture.UnifiedTernary81Rows121314
