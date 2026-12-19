import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,8): 12 new classes

Formalizes the 12 new exact face-price Bottom-helper paths of
n-45d5a9e039 on row (2,8) at `t = 664, 738, 1132, 1546, 2196,
2851, 2933, 3004, 4252, 4810, 5038, 5112 (mod 6561)`, each at
every Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
12 whole ternary progressions only (each 1/6561 of the row
parameter, not lifts of the mod-2187 classes, which are excluded;
parent t=664 mod 2187 has all three lifts paid by separate
certificates, no mod-2187 certificate): no whole row is closed,
neither callback is discharged, and Collatz itself remains open.
Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Binary overlap not computed, no net coverage
claimed. Row (2,9) mod 6561 is not included. -/

namespace CollatzConjecture.UnifiedTernary6561Row8
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,8), `t = 664 + 6561z`: buyer `97931026 + 967458816z`. -/
def route8r664 : Chain :=
  ⟨⟨97931026, 967458816⟩, 14,
    [⟨⟨51585067, 509607936⟩, true, 21, 21⟩,
     ⟨⟨29016532, 286654464⟩, false, 17, 17⟩,
     ⟨⟨29016523, 286654464⟩, false, 17, 17⟩,
     ⟨⟨30568843, 301989888⟩, false, 25, 25⟩,
     ⟨⟨51584788, 509607936⟩, true, 21, 21⟩,
     ⟨⟨11463346, 113246208⟩, false, 22, 22⟩,
     ⟨⟨91706779, 905969664⟩, false, 25, 25⟩], 14⟩

theorem row8r664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97931026 967458816 :=
  path (face J) hinv route8r664 (by decide +kernel)

/-- Row (2,8), `t = 738 + 6561z`: buyer `108842770 + 967458816z`. -/
def route8r738 : Chain :=
  ⟨⟨108842770, 967458816⟩, 14,
    [⟨⟨12740626, 113246208⟩, true, 22, 22⟩,
     ⟨⟨33975028, 301989888⟩, true, 25, 25⟩,
     ⟨⟨67950100, 603979776⟩, true, 26, 26⟩,
     ⟨⟨38221876, 339738624⟩, false, 22, 22⟩], 14⟩

theorem row8r738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108842770 967458816 :=
  path (face J) hinv route8r738 (by decide +kernel)

/-- Row (2,8), `t = 1132 + 6561z`: buyer `166940434 + 967458816z`. -/
def route8r1132 : Chain :=
  ⟨⟨166940434, 967458816⟩, 14,
    [⟨⟨104220091, 603979776⟩, true, 26, 26⟩,
     ⟨⟨87935698, 509607936⟩, false, 21, 21⟩], 14⟩

theorem row8r1132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166940434 967458816 :=
  path (face J) hinv route8r1132 (by decide +kernel)

/-- Row (2,8), `t = 1546 + 6561z`: buyer `227987218 + 967458816z`. -/
def route8r1546 : Chain :=
  ⟨⟨227987218, 967458816⟩, 14,
    [⟨⟨80061355, 339738624⟩, true, 22, 22⟩,
     ⟨⟨8895691, 37748736⟩, false, 22, 22⟩,
     ⟨⟨15011506, 63700992⟩, false, 18, 18⟩,
     ⟨⟨213496948, 905969664⟩, false, 25, 25⟩,
     ⟨⟨180138043, 764411904⟩, false, 20, 20⟩], 14⟩

theorem row8r1546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227987218 967458816 :=
  path (face J) hinv route8r1546 (by decide +kernel)

/-- Row (2,8), `t = 2196 + 6561z`: buyer `323833618 + 967458816z`. -/
def route8r2196 : Chain :=
  ⟨⟨323833618, 967458816⟩, 14,
    [⟨⟨191901403, 573308928⟩, false, 18, 18⟩,
     ⟨⟨50541931, 150994944⟩, true, 24, 24⟩,
     ⟨⟨202167730, 603979776⟩, true, 26, 26⟩,
     ⟨⟨113719348, 339738624⟩, false, 22, 22⟩], 14⟩

theorem row8r2196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323833618 967458816 :=
  path (face J) hinv route8r2196 (by decide +kernel)

/-- Row (2,8), `t = 2851 + 6561z`: buyer `420417298 + 967458816z`. -/
def route8r2851 : Chain :=
  ⟨⟨420417298, 967458816⟩, 14,
    [⟨⟨221454379, 509607936⟩, true, 21, 21⟩,
     ⟨⟨147636235, 339738624⟩, false, 22, 22⟩,
     ⟨⟨32808052, 75497472⟩, true, 23, 23⟩,
     ⟨⟨18454546, 42467328⟩, false, 19, 19⟩,
     ⟨⟨55363636, 127401984⟩, true, 19, 19⟩,
     ⟨⟨65616148, 150994944⟩, false, 24, 24⟩,
     ⟨⟨49212082, 113246208⟩, false, 22, 22⟩,
     ⟨⟨393696667, 905969664⟩, false, 25, 25⟩], 14⟩

theorem row8r2851_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 420417298 967458816 :=
  path (face J) hinv route8r2851 (by decide +kernel)

/-- Row (2,8), `t = 2933 + 6561z`: buyer `432508690 + 967458816z`. -/
def route8r2933 : Chain :=
  ⟨⟨432508690, 967458816⟩, 14,
    [⟨⟨227823508, 509607936⟩, true, 21, 21⟩,
     ⟨⟨270013042, 603979776⟩, false, 26, 26⟩], 14⟩

theorem row8r2933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 432508690 967458816 :=
  path (face J) hinv route8r2933 (by decide +kernel)

/-- Row (2,8), `t = 3004 + 6561z`: buyer `442978066 + 967458816z`. -/
def route8r3004 : Chain :=
  ⟨⟨442978066, 967458816⟩, 14,
    [⟨⟨155558827, 339738624⟩, true, 22, 22⟩,
     ⟨⟨138274507, 301989888⟩, false, 25, 25⟩,
     ⟨⟨350007355, 764411904⟩, false, 20, 20⟩], 14⟩

theorem row8r3004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 442978066 967458816 :=
  path (face J) hinv route8r3004 (by decide +kernel)

/-- Row (2,8), `t = 4252 + 6561z`: buyer `627003154 + 967458816z`. -/
def route8r4252 : Chain :=
  ⟨⟨627003154, 967458816⟩, 14,
    [⟨⟨123852475, 191102976⟩, true, 18, 18⟩,
     ⟨⟨24464683, 37748736⟩, false, 22, 22⟩,
     ⟨⟨587152468, 905969664⟩, false, 25, 25⟩], 14⟩

theorem row8r4252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 627003154 967458816 :=
  path (face J) hinv route8r4252 (by decide +kernel)

/-- Row (2,8), `t = 4810 + 6561z`: buyer `709283602 + 967458816z`. -/
def route8r4810 : Chain :=
  ⟨⟨709283602, 967458816⟩, 14,
    [⟨⟨420316210, 573308928⟩, true, 18, 18⟩,
     ⟨⟨8756587, 11943936⟩, false, 14, 14⟩,
     ⟨⟨221401108, 301989888⟩, true, 25, 25⟩,
     ⟨⟨442802260, 603979776⟩, false, 26, 26⟩], 14⟩

theorem row8r4810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 709283602 967458816 :=
  path (face J) hinv route8r4810 (by decide +kernel)

/-- Row (2,8), `t = 5038 + 6561z`: buyer `742903570 + 967458816z`. -/
def route8r5038 : Chain :=
  ⟨⟨742903570, 967458816⟩, 14,
    [⟨⟨391323691, 509607936⟩, true, 21, 21⟩,
     ⟨⟨231895252, 301989888⟩, false, 25, 25⟩,
     ⟨⟨260882155, 339738624⟩, false, 22, 22⟩,
     ⟨⟨586984852, 764411904⟩, true, 20, 20⟩,
     ⟨⟨463790548, 603979776⟩, true, 26, 26⟩,
     ⟨⟨86960818, 113246208⟩, false, 22, 22⟩,
     ⟨⟨695686555, 905969664⟩, false, 25, 25⟩], 14⟩

theorem row8r5038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 742903570 967458816 :=
  path (face J) hinv route8r5038 (by decide +kernel)

/-- Row (2,8), `t = 5112 + 6561z`: buyer `753815314 + 967458816z`. -/
def route8r5112 : Chain :=
  ⟨⟨753815314, 967458816⟩, 14,
    [⟨⟨88238098, 113246208⟩, true, 22, 22⟩,
     ⟨⟨6979771, 8957952⟩, false, 12, 12⟩,
     ⟨⟨58825396, 75497472⟩, true, 23, 23⟩,
     ⟨⟨264714292, 339738624⟩, false, 22, 22⟩], 14⟩

theorem row8r5112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 753815314 967458816 :=
  path (face J) hinv route8r5112 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row8
