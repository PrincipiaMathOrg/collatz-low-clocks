import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-2187 lines on row (2,9): 22 new classes

Formalizes the 22 new exact face-price Bottom-helper paths of
n-8c5161e217 on row (2,9) at `t = 89, 197, 323, 407, 413, 524, 540,
549, 657, 669, 777, 848, 896, 927, 981, 1138, 1333, 1384, 1428,
1434, 1980, 2001 (mod 2187)`, each at every Unified rank
`WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
22 whole ternary progressions only (each 1/2187 of the row
parameter, not lifts of the mod-729 classes of n-4d926c8692, which
are excluded): no whole row is closed, neither callback is
discharged, and Collatz itself remains open. Unified Height-1 alone
would not prove Collatz; other Bottom floors remain. Binary overlap
not computed, no net coverage claimed. Row (2,10) mod 2187 is not
included. -/

namespace CollatzConjecture.UnifiedTernary2187Row9
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9), `t = 89 + 2187z`: buyer `26488594 + 644972544z`. -/
def route9r89 : Chain :=
  ⟨⟨26488594, 644972544⟩, 15,
    [⟨⟨12402523, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r89_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26488594 644972544 :=
  path (face J) hinv route9r89 (by decide +kernel)

/-- Row (2,9), `t = 197 + 2187z`: buyer `58339090 + 644972544z`. -/
def route9r197 : Chain :=
  ⟨⟨58339090, 644972544⟩, 15,
    [⟨⟨34571314, 382205952⟩, true, 19, 19⟩,
     ⟨⟨8642827, 95551488⟩, false, 17, 17⟩,
     ⟨⟨1920628, 21233664⟩, true, 18, 18⟩,
     ⟨⟨27315604, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58339090 644972544 :=
  path (face J) hinv route9r197 (by decide +kernel)

/-- Row (2,9), `t = 323 + 2187z`: buyer `95498002 + 644972544z`. -/
def route9r323 : Chain :=
  ⟨⟨95498002, 644972544⟩, 15,
    [⟨⟨18863803, 127401984⟩, true, 19, 19⟩,
     ⟨⟨22357099, 150994944⟩, false, 24, 24⟩], 15⟩

theorem row9r323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95498002 644972544 :=
  path (face J) hinv route9r323 (by decide +kernel)

/-- Row (2,9), `t = 407 + 2187z`: buyer `120270610 + 644972544z`. -/
def route9r407 : Chain :=
  ⟨⟨120270610, 644972544⟩, 15,
    [⟨⟨112626523, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120270610 644972544 :=
  path (face J) hinv route9r407 (by decide +kernel)

/-- Row (2,9), `t = 413 + 2187z`: buyer `122040082 + 644972544z`. -/
def route9r413 : Chain :=
  ⟨⟨122040082, 644972544⟩, 15,
    [⟨⟨72320050, 382205952⟩, true, 19, 19⟩,
     ⟨⟨24106699, 127401984⟩, true, 19, 19⟩,
     ⟨⟨5357044, 28311552⟩, true, 20, 20⟩,
     ⟨⟨24106708, 127401984⟩, false, 19, 19⟩,
     ⟨⟨42856372, 226492416⟩, true, 23, 23⟩,
     ⟨⟨14285458, 75497472⟩, false, 23, 23⟩,
     ⟨⟨114283531, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122040082 644972544 :=
  path (face J) hinv route9r413 (by decide +kernel)

/-- Row (2,9), `t = 524 + 2187z`: buyer `154775314 + 644972544z`. -/
def route9r524 : Chain :=
  ⟨⟨154775314, 644972544⟩, 15,
    [⟨⟨61145803, 254803968⟩, true, 20, 20⟩,
     ⟨⟨72469099, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154775314 644972544 :=
  path (face J) hinv route9r524 (by decide +kernel)

/-- Row (2,9), `t = 540 + 2187z`: buyer `159493906 + 644972544z`. -/
def route9r540 : Chain :=
  ⟨⟨159493906, 644972544⟩, 15,
    [⟨⟨149356891, 603979776⟩, true, 26, 26⟩,
     ⟨⟨35443090, 143327232⟩, false, 16, 16⟩], 15⟩

theorem row9r540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159493906 644972544 :=
  path (face J) hinv route9r540 (by decide +kernel)

/-- Row (2,9), `t = 549 + 2187z`: buyer `162148114 + 644972544z`. -/
def route9r549 : Chain :=
  ⟨⟨162148114, 644972544⟩, 15,
    [⟨⟨75921202, 301989888⟩, true, 25, 25⟩,
     ⟨⟨18980308, 75497472⟩, true, 23, 23⟩,
     ⟨⟨1334548, 5308416⟩, false, 16, 16⟩,
     ⟨⟨36032914, 143327232⟩, false, 16, 16⟩], 15⟩

theorem row9r549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162148114 644972544 :=
  path (face J) hinv route9r549 (by decide +kernel)

/-- Row (2,9), `t = 657 + 2187z`: buyer `193998610 + 644972544z`. -/
def route9r657 : Chain :=
  ⟨⟨193998610, 644972544⟩, 15,
    [⟨⟨90834283, 301989888⟩, true, 25, 25⟩,
     ⟨⟨43110802, 143327232⟩, false, 16, 16⟩], 15⟩

theorem row9r657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193998610 644972544 :=
  path (face J) hinv route9r657 (by decide +kernel)

/-- Row (2,9), `t = 669 + 2187z`: buyer `197537554 + 644972544z`. -/
def route9r669 : Chain :=
  ⟨⟨197537554, 644972544⟩, 15,
    [⟨⟨92491291, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197537554 644972544 :=
  path (face J) hinv route9r669 (by decide +kernel)

/-- Row (2,9), `t = 777 + 2187z`: buyer `229388050 + 644972544z`. -/
def route9r777 : Chain :=
  ⟨⟨229388050, 644972544⟩, 15,
    [⟨⟨203900491, 573308928⟩, true, 18, 18⟩,
     ⟨⟨157330, 442368⟩, true, 14, 14⟩,
     ⟨⟨107404372, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229388050 644972544 :=
  path (face J) hinv route9r777 (by decide +kernel)

/-- Row (2,9), `t = 848 + 2187z`: buyer `250326802 + 644972544z`. -/
def route9r848 : Chain :=
  ⟨⟨250326802, 644972544⟩, 15,
    [⟨⟨98894539, 254803968⟩, true, 20, 20⟩,
     ⟨⟨125163442, 322486272⟩, false, 14, 14⟩,
     ⟨⟨197789131, 509607936⟩, false, 21, 21⟩,
     ⟨⟨234416683, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250326802 644972544 :=
  path (face J) hinv route9r848 (by decide +kernel)

/-- Row (2,9), `t = 896 + 2187z`: buyer `264482578 + 644972544z`. -/
def route9r896 : Chain :=
  ⟨⟨264482578, 644972544⟩, 15,
    [⟨⟨46438642, 113246208⟩, true, 22, 22⟩,
     ⟨⟨247672756, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 264482578 644972544 :=
  path (face J) hinv route9r896 (by decide +kernel)

/-- Row (2,9), `t = 927 + 2187z`: buyer `273624850 + 644972544z`. -/
def route9r927 : Chain :=
  ⟨⟨273624850, 644972544⟩, 15,
    [⟨⟨256233970, 603979776⟩, true, 26, 26⟩,
     ⟨⟨60805522, 143327232⟩, false, 16, 16⟩], 15⟩

theorem row9r927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273624850 644972544 :=
  path (face J) hinv route9r927 (by decide +kernel)

/-- Row (2,9), `t = 981 + 2187z`: buyer `289550098 + 644972544z`. -/
def route9r981 : Chain :=
  ⟨⟨289550098, 644972544⟩, 15,
    [⟨⟨271147051, 603979776⟩, true, 26, 26⟩,
     ⟨⟨64344466, 143327232⟩, false, 16, 16⟩], 15⟩

theorem row9r981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289550098 644972544 :=
  path (face J) hinv route9r981 (by decide +kernel)

/-- Row (2,9), `t = 1138 + 2187z`: buyer `335851282 + 644972544z`. -/
def route9r1138 : Chain :=
  ⟨⟨335851282, 644972544⟩, 15,
    [⟨⟨314505451, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r1138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335851282 644972544 :=
  path (face J) hinv route9r1138 (by decide +kernel)

/-- Row (2,9), `t = 1333 + 2187z`: buyer `393359122 + 644972544z`. -/
def route9r1333 : Chain :=
  ⟨⟨393359122, 644972544⟩, 15,
    [⟨⟨184179124, 301989888⟩, true, 25, 25⟩,
     ⟨⟨103600756, 169869312⟩, false, 21, 21⟩], 15⟩

theorem row9r1333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 393359122 644972544 :=
  path (face J) hinv route9r1333 (by decide +kernel)

/-- Row (2,9), `t = 1384 + 2187z`: buyer `408399634 + 644972544z`. -/
def route9r1384 : Chain :=
  ⟨⟨408399634, 644972544⟩, 15,
    [⟨⟨286832116, 452984832⟩, true, 24, 24⟩,
     ⟨⟨47805355, 75497472⟩, false, 23, 23⟩,
     ⟨⟨191221426, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2240875, 3538944⟩, false, 17, 17⟩,
     ⟨⟨107562043, 169869312⟩, false, 21, 21⟩], 15⟩

theorem row9r1384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408399634 644972544 :=
  path (face J) hinv route9r1384 (by decide +kernel)

/-- Row (2,9), `t = 1428 + 2187z`: buyer `421375762 + 644972544z`. -/
def route9r1428 : Chain :=
  ⟨⟨421375762, 644972544⟩, 15,
    [⟨⟨394594219, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r1428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 421375762 644972544 :=
  path (face J) hinv route9r1428 (by decide +kernel)

/-- Row (2,9), `t = 1434 + 2187z`: buyer `423145234 + 644972544z`. -/
def route9r1434 : Chain :=
  ⟨⟨423145234, 644972544⟩, 15,
    [⟨⟨376129099, 573308928⟩, true, 18, 18⟩,
     ⟨⟨396251227, 603979776⟩, true, 26, 26⟩], 15⟩

theorem row9r1434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 423145234 644972544 :=
  path (face J) hinv route9r1434 (by decide +kernel)

/-- Row (2,9), `t = 1980 + 2187z`: buyer `584167186 + 644972544z`. -/
def route9r1980 : Chain :=
  ⟨⟨584167186, 644972544⟩, 15,
    [⟨⟨136759762, 150994944⟩, true, 24, 24⟩,
     ⟨⟨102569842, 113246208⟩, true, 22, 22⟩,
     ⟨⟨519259924, 573308928⟩, true, 18, 18⟩,
     ⟨⟨68379787, 75497472⟩, true, 23, 23⟩,
     ⟨⟨570475, 629856⟩, true, 5, 5⟩,
     ⟨⟨129814930, 143327232⟩, false, 16, 16⟩], 15⟩

theorem row9r1980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 584167186 644972544 :=
  path (face J) hinv route9r1980 (by decide +kernel)

/-- Row (2,9), `t = 2001 + 2187z`: buyer `590360338 + 644972544z`. -/
def route9r2001 : Chain :=
  ⟨⟨590360338, 644972544⟩, 15,
    [⟨⟨524764747, 573308928⟩, true, 18, 18⟩,
     ⟨⟨1214731, 1327104⟩, true, 14, 14⟩,
     ⟨⟨17276203, 18874368⟩, true, 21, 21⟩,
     ⟨⟨310971700, 339738624⟩, false, 22, 22⟩], 15⟩

theorem row9r2001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 590360338 644972544 :=
  path (face J) hinv route9r2001 (by decide +kernel)

end CollatzConjecture.UnifiedTernary2187Row9
