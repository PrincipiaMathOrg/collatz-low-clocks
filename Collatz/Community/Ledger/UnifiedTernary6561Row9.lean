import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,9): 57 new classes

Formalizes the 57 new exact face-price Bottom-helper paths of
n-45d5a9e039 on row (2,9) (t list in note.md, mod 6561), each
at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 57 whole ternary progressions only (each 1/6561
of the row parameter, not lifts of the mod-2187 classes, which
are excluded; parent t=2093 mod 2187 has all three lifts paid
by separate certificates, no mod-2187 certificate): no whole
row is closed, neither callback is discharged, and Collatz
itself remains open. Unified Height-1 alone would not prove
Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary6561Row9
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9), `t = 9 + 6561z`: buyer `2895634 + 1934917632z`. -/
def route9r9 : Chain :=
  ⟨⟨2895634, 1934917632⟩, 15,
    [⟨⟨1807732, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨451954, 301989888⟩, false, 25, 25⟩,
     ⟨⟨677899, 452984832⟩, false, 24, 24⟩,
     ⟨⟨643474, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r9_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2895634 1934917632 :=
  path (face J) hinv route9r9 (by decide +kernel)

/-- Row (2,9), `t = 27 + 6561z`: buyer `8204050 + 1934917632z`. -/
def route9r27 : Chain :=
  ⟨⟨8204050, 1934917632⟩, 15,
    [⟨⟨5121748, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨80011, 18874368⟩, true, 21, 21⟩,
     ⟨⟨50635, 11943936⟩, true, 14, 14⟩,
     ⟨⟨1823122, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r27_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8204050 1934917632 :=
  path (face J) hinv route9r27 (by decide +kernel)

/-- Row (2,9), `t = 248 + 6561z`: buyer `73379602 + 1934917632z`. -/
def route9r248 : Chain :=
  ⟨⟨73379602, 1934917632⟩, 15,
    [⟨⟨45810523, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73379602 1934917632 :=
  path (face J) hinv route9r248 (by decide +kernel)

/-- Row (2,9), `t = 532 + 6561z`: buyer `157134610 + 1934917632z`. -/
def route9r532 : Chain :=
  ⟨⟨157134610, 1934917632⟩, 15,
    [⟨⟨98098363, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨98098354, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨124155739, 1528823808⟩, true, 21, 21⟩], 15⟩

theorem row9r532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157134610 1934917632 :=
  path (face J) hinv route9r532 (by decide +kernel)

/-- Row (2,9), `t = 594 + 6561z`: buyer `175419154 + 1934917632z`. -/
def route9r594 : Chain :=
  ⟨⟨175419154, 1934917632⟩, 15,
    [⟨⟨164269972, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨54756658, 603979776⟩, false, 26, 26⟩,
     ⟨⟨38982034, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175419154 1934917632 :=
  path (face J) hinv route9r594 (by decide +kernel)

/-- Row (2,9), `t = 613 + 6561z`: buyer `181022482 + 1934917632z`. -/
def route9r613 : Chain :=
  ⟨⟨181022482, 1934917632⟩, 15,
    [⟨⟨113011444, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨169517332, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨11919124, 127401984⟩, false, 19, 19⟩,
     ⟨⟨42379291, 452984832⟩, false, 24, 24⟩], 15⟩

theorem row9r613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181022482 1934917632 :=
  path (face J) hinv route9r613 (by decide +kernel)

/-- Row (2,9), `t = 655 + 6561z`: buyer `193408786 + 1934917632z`. -/
def route9r655 : Chain :=
  ⟨⟨193408786, 1934917632⟩, 15,
    [⟨⟨135837172, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨120744244, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨55963, 559872⟩, false, 8, 8⟩,
     ⟨⟨50938939, 509607936⟩, false, 21, 21⟩], 15⟩

theorem row9r655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193408786 1934917632 :=
  path (face J) hinv route9r655 (by decide +kernel)

/-- Row (2,9), `t = 764 + 6561z`: buyer `225554194 + 1934917632z`. -/
def route9r764 : Chain :=
  ⟨⟨225554194, 1934917632⟩, 15,
    [⟨⟨133661746, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨6265387, 53747712⟩, false, 13, 13⟩,
     ⟨⟨3300283, 28311552⟩, true, 20, 20⟩,
     ⟨⟨105609556, 905969664⟩, false, 25, 25⟩,
     ⟨⟨140812372, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225554194 1934917632 :=
  path (face J) hinv route9r764 (by decide +kernel)

/-- Row (2,9), `t = 936 + 6561z`: buyer `276279058 + 1934917632z`. -/
def route9r936 : Chain :=
  ⟨⟨276279058, 1934917632⟩, 15,
    [⟨⟨86239828, 603979776⟩, true, 26, 26⟩,
     ⟨⟨218294740, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨245581579, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨245581588, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3031858, 21233664⟩, false, 18, 18⟩,
     ⟨⟨269803, 1889568⟩, true, 5, 5⟩,
     ⟨⟨61395346, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276279058 1934917632 :=
  path (face J) hinv route9r936 (by decide +kernel)

/-- Row (2,9), `t = 1029 + 6561z`: buyer `303705874 + 1934917632z`. -/
def route9r1029 : Chain :=
  ⟨⟨303705874, 1934917632⟩, 15,
    [⟨⟨269960779, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨4443796, 28311552⟩, true, 20, 20⟩,
     ⟨⟨1481266, 9437184⟩, false, 20, 20⟩,
     ⟨⟨159976756, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r1029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303705874 1934917632 :=
  path (face J) hinv route9r1029 (by decide +kernel)

/-- Row (2,9), `t = 1181 + 6561z`: buyer `348532498 + 1934917632z`. -/
def route9r1181 : Chain :=
  ⟨⟨348532498, 1934917632⟩, 15,
    [⟨⟨217587124, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨122392756, 679477248⟩, false, 23, 23⟩], 15⟩

theorem row9r1181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 348532498 1934917632 :=
  path (face J) hinv route9r1181 (by decide +kernel)

/-- Row (2,9), `t = 1515 + 6561z`: buyer `447033106 + 1934917632z`. -/
def route9r1515 : Chain :=
  ⟨⟨447033106, 1934917632⟩, 15,
    [⟨⟨397362763, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨139539988, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2452852, 10616832⟩, true, 17, 17⟩,
     ⟨⟨3270475, 14155776⟩, false, 19, 19⟩,
     ⟨⟨235474228, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r1515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 447033106 1934917632 :=
  path (face J) hinv route9r1515 (by decide +kernel)

/-- Row (2,9), `t = 1538 + 6561z`: buyer `453816082 + 1934917632z`. -/
def route9r1538 : Chain :=
  ⟨⟨453816082, 1934917632⟩, 15,
    [⟨⟨89642683, 382205952⟩, true, 19, 19⟩,
     ⟨⟨239047156, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨70828786, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r1538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 453816082 1934917632 :=
  path (face J) hinv route9r1538 (by decide +kernel)

/-- Row (2,9), `t = 1751 + 6561z`: buyer `516632338 + 1934917632z`. -/
def route9r1751 : Chain :=
  ⟨⟨516632338, 1934917632⟩, 15,
    [⟨⟨362847403, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨40316338, 150994944⟩, false, 24, 24⟩,
     ⟨⟨161265556, 603979776⟩, false, 26, 26⟩,
     ⟨⟨15118642, 56623104⟩, true, 21, 21⟩,
     ⟨⟨80632756, 301989888⟩, false, 25, 25⟩], 15⟩

theorem row9r1751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 516632338 1934917632 :=
  path (face J) hinv route9r1751 (by decide +kernel)

/-- Row (2,9), `t = 1785 + 6561z`: buyer `526659346 + 1934917632z`. -/
def route9r1785 : Chain :=
  ⟨⟨526659346, 1934917632⟩, 15,
    [⟨⟨468141643, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨4334635, 15925248⟩, false, 16, 16⟩,
     ⟨⟨468138196, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨10274635, 37748736⟩, true, 22, 22⟩,
     ⟨⟨328790836, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r1785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 526659346 1934917632 :=
  path (face J) hinv route9r1785 (by decide +kernel)

/-- Row (2,9), `t = 1855 + 6561z`: buyer `547303186 + 1934917632z`. -/
def route9r1855 : Chain :=
  ⟨⟨547303186, 1934917632⟩, 15,
    [⟨⟨341678683, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r1855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 547303186 1934917632 :=
  path (face J) hinv route9r1855 (by decide +kernel)

/-- Row (2,9), `t = 2093 + 6561z`: buyer `617492242 + 1934917632z`. -/
def route9r2093 : Chain :=
  ⟨⟨617492242, 1934917632⟩, 15,
    [⟨⟨325263403, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨192748564, 603979776⟩, false, 26, 26⟩,
     ⟨⟨91480276, 286654464⟩, true, 17, 17⟩,
     ⟨⟨192749131, 603979776⟩, false, 26, 26⟩,
     ⟨⟨8576299, 26873856⟩, false, 12, 12⟩,
     ⟨⟨192748978, 603979776⟩, true, 26, 26⟩,
     ⟨⟨81315892, 254803968⟩, false, 20, 20⟩,
     ⟨⟨24093595, 75497472⟩, true, 23, 23⟩,
     ⟨⟨72280756, 226492416⟩, false, 23, 23⟩], 15⟩

theorem row9r2093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 617492242 1934917632 :=
  path (face J) hinv route9r2093 (by decide +kernel)

/-- Row (2,9), `t = 2290 + 6561z`: buyer `675589906 + 1934917632z`. -/
def route9r2290 : Chain :=
  ⟨⟨675589906, 1934917632⟩, 15,
    [⟨⟨421767451, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r2290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 675589906 1934917632 :=
  path (face J) hinv route9r2290 (by decide +kernel)

/-- Row (2,9), `t = 2370 + 6561z`: buyer `699182866 + 1934917632z`. -/
def route9r2370 : Chain :=
  ⟨⟨699182866, 1934917632⟩, 15,
    [⟨⟨621495883, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨81843058, 226492416⟩, true, 23, 23⟩,
     ⟨⟨46036747, 127401984⟩, true, 19, 19⟩,
     ⟨⟨327372436, 905969664⟩, true, 25, 25⟩,
     ⟨⟨163686196, 452984832⟩, false, 24, 24⟩,
     ⟨⟨116530507, 322486272⟩, true, 14, 14⟩,
     ⟨⟨218248210, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r2370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 699182866 1934917632 :=
  path (face J) hinv route9r2370 (by decide +kernel)

/-- Row (2,9), `t = 2484 + 6561z`: buyer `732802834 + 1934917632z`. -/
def route9r2484 : Chain :=
  ⟨⟨732802834, 1934917632⟩, 15,
    [⟨⟨457485202, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨686227762, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨171556939, 452984832⟩, true, 24, 24⟩,
     ⟨⟨57185650, 150994944⟩, false, 24, 24⟩,
     ⟨⟨162845074, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r2484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 732802834 1934917632 :=
  path (face J) hinv route9r2484 (by decide +kernel)

/-- Row (2,9), `t = 2503 + 6561z`: buyer `738406162 + 1934917632z`. -/
def route9r2503 : Chain :=
  ⟨⟨738406162, 1934917632⟩, 15,
    [⟨⟨230491666, 603979776⟩, true, 26, 26⟩,
     ⟨⟨691475122, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨34612795, 90699264⟩, true, 9, 9⟩,
     ⟨⟨172868779, 452984832⟩, true, 24, 24⟩,
     ⟨⟨691474996, 1811939328⟩, false, 26, 26⟩], 15⟩

theorem row9r2503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 738406162 1934917632 :=
  path (face J) hinv route9r2503 (by decide +kernel)

/-- Row (2,9), `t = 2777 + 6561z`: buyer `819212050 + 1934917632z`. -/
def route9r2777 : Chain :=
  ⟨⟨819212050, 1934917632⟩, 15,
    [⟨⟨287679403, 679477248⟩, true, 23, 23⟩,
     ⟨⟨767144818, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨53939890, 127401984⟩, false, 19, 19⟩,
     ⟨⟨11986642, 28311552⟩, true, 20, 20⟩,
     ⟨⟨63928756, 150994944⟩, false, 24, 24⟩], 15⟩

theorem row9r2777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 819212050 1934917632 :=
  path (face J) hinv route9r2777 (by decide +kernel)

/-- Row (2,9), `t = 2793 + 6561z`: buyer `823930642 + 1934917632z`. -/
def route9r2793 : Chain :=
  ⟨⟨823930642, 1934917632⟩, 15,
    [⟨⟨732382795, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨411965362, 967458816⟩, false, 14, 14⟩,
     ⟨⟨128593972, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2542996, 5971968⟩, false, 13, 13⟩,
     ⟨⟨771563764, 1811939328⟩, false, 26, 26⟩], 15⟩

theorem row9r2793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 823930642 1934917632 :=
  path (face J) hinv route9r2793 (by decide +kernel)

/-- Row (2,9), `t = 2834 + 6561z`: buyer `836022034 + 1934917632z`. -/
def route9r2834 : Chain :=
  ⟨⟨836022034, 1934917632⟩, 15,
    [⟨⟨165140155, 382205952⟩, true, 19, 19⟩,
     ⟨⟨260962219, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r2834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 836022034 1934917632 :=
  path (face J) hinv route9r2834 (by decide +kernel)

/-- Row (2,9), `t = 2973 + 6561z`: buyer `877014802 + 1934917632z`. -/
def route9r2973 : Chain :=
  ⟨⟨877014802, 1934917632⟩, 15,
    [⟨⟨779568715, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨547516018, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨136879003, 301989888⟩, true, 25, 25⟩,
     ⟨⟨461966644, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r2973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 877014802 1934917632 :=
  path (face J) hinv route9r2973 (by decide +kernel)

/-- Row (2,9), `t = 3018 + 6561z`: buyer `890285842 + 1934917632z`. -/
def route9r3018 : Chain :=
  ⟨⟨890285842, 1934917632⟩, 15,
    [⟨⟨555801067, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r3018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 890285842 1934917632 :=
  path (face J) hinv route9r3018 (by decide +kernel)

/-- Row (2,9), `t = 3027 + 6561z`: buyer `892940050 + 1934917632z`. -/
def route9r3027 : Chain :=
  ⟨⟨892940050, 1934917632⟩, 15,
    [⟨⟨793724491, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨557458075, 1207959552⟩, true, 27, 27⟩], 15⟩

theorem row9r3027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 892940050 1934917632 :=
  path (face J) hinv route9r3027 (by decide +kernel)

/-- Row (2,9), `t = 3204 + 6561z`: buyer `945139474 + 1934917632z`. -/
def route9r3204 : Chain :=
  ⟨⟨945139474, 1934917632⟩, 15,
    [⟨⟨885068884, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨373388500, 764411904⟩, false, 20, 20⟩,
     ⟨⟨157523275, 322486272⟩, true, 14, 14⟩,
     ⟨⟨73755739, 150994944⟩, true, 24, 24⟩,
     ⟨⟨210030994, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r3204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 945139474 1934917632 :=
  path (face J) hinv route9r3204 (by decide +kernel)

/-- Row (2,9), `t = 3459 + 6561z`: buyer `1020342034 + 1934917632z`. -/
def route9r3459 : Chain :=
  ⟨⟨1020342034, 1934917632⟩, 15,
    [⟨⟨906970699, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨716618674, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨179154676, 339738624⟩, true, 22, 22⟩,
     ⟨⟨79624306, 150994944⟩, true, 24, 24⟩,
     ⟨⟨537464116, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r3459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1020342034 1934917632 :=
  path (face J) hinv route9r3459 (by decide +kernel)

/-- Row (2,9), `t = 3482 + 6561z`: buyer `1027125010 + 1934917632z`. -/
def route9r3482 : Chain :=
  ⟨⟨1027125010, 1934917632⟩, 15,
    [⟨⟨202888891, 382205952⟩, true, 19, 19⟩,
     ⟨⟨264178, 497664⟩, true, 11, 11⟩,
     ⟨⟨80153812, 150994944⟩, false, 24, 24⟩,
     ⟨⟨641229076, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨961843627, 1811939328⟩, true, 26, 26⟩], 15⟩

theorem row9r3482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1027125010 1934917632 :=
  path (face J) hinv route9r3482 (by decide +kernel)

/-- Row (2,9), `t = 3704 + 6561z`: buyer `1092595474 + 1934917632z`. -/
def route9r3704 : Chain :=
  ⟨⟨1092595474, 1934917632⟩, 15,
    [⟨⟨287761771, 509607936⟩, true, 21, 21⟩,
     ⟨⟨341050987, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r3704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1092595474 1934917632 :=
  path (face J) hinv route9r3704 (by decide +kernel)

/-- Row (2,9), `t = 3879 + 6561z`: buyer `1144205074 + 1934917632z`. -/
def route9r3879 : Chain :=
  ⟨⟨1144205074, 1934917632⟩, 15,
    [⟨⟨714321595, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨254267794, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r3879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1144205074 1934917632 :=
  path (face J) hinv route9r3879 (by decide +kernel)

/-- Row (2,9), `t = 3960 + 6561z`: buyer `1168092946 + 1934917632z`. -/
def route9r3960 : Chain :=
  ⟨⟨1168092946, 1934917632⟩, 15,
    [⟨⟨729234676, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨32447026, 53747712⟩, false, 13, 13⟩,
     ⟨⟨461468818, 764411904⟩, true, 20, 20⟩,
     ⟨⟨259576210, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r3960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1168092946 1934917632 :=
  path (face J) hinv route9r3960 (by decide +kernel)

/-- Row (2,9), `t = 3977 + 6561z`: buyer `1173106450 + 1934917632z`. -/
def route9r3977 : Chain :=
  ⟨⟨1173106450, 1934917632⟩, 15,
    [⟨⟨695174194, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨68659147, 113246208⟩, true, 22, 22⟩,
     ⟨⟨173793556, 286654464⟩, false, 17, 17⟩,
     ⟨⟨366182290, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r3977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1173106450 1934917632 :=
  path (face J) hinv route9r3977 (by decide +kernel)

/-- Row (2,9), `t = 4091 + 6561z`: buyer `1206726418 + 1934917632z`. -/
def route9r4091 : Chain :=
  ⟨⟨1206726418, 1934917632⟩, 15,
    [⟨⟨423761266, 679477248⟩, true, 23, 23⟩,
     ⟨⟨94169170, 150994944⟩, false, 24, 24⟩], 15⟩

theorem row9r4091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1206726418 1934917632 :=
  path (face J) hinv route9r4091 (by decide +kernel)

/-- Row (2,9), `t = 4190 + 6561z`: buyer `1235922706 + 1934917632z`. -/
def route9r4190 : Chain :=
  ⟨⟨1235922706, 1934917632⟩, 15,
    [⟨⟨325510507, 509607936⟩, true, 21, 21⟩,
     ⟨⟨771580180, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨238411, 373248⟩, false, 9, 9⟩,
     ⟨⟨771580459, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r4190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1235922706 1934917632 :=
  path (face J) hinv route9r4190 (by decide +kernel)

/-- Row (2,9), `t = 4280 + 6561z`: buyer `1262464786 + 1934917632z`. -/
def route9r4280 : Chain :=
  ⟨⟨1262464786, 1934917632⟩, 15,
    [⟨⟨665002027, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨788150548, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨147778228, 226492416⟩, false, 23, 23⟩], 15⟩

theorem row9r4280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1262464786 1934917632 :=
  path (face J) hinv route9r4280 (by decide +kernel)

/-- Row (2,9), `t = 4300 + 6561z`: buyer `1268363026 + 1934917632z`. -/
def route9r4300 : Chain :=
  ⟨⟨1268363026, 1934917632⟩, 15,
    [⟨⟨890811892, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨281858482, 429981696⟩, false, 16, 16⟩,
     ⟨⟨395916436, 603979776⟩, true, 26, 26⟩,
     ⟨⟨367003, 559872⟩, false, 8, 8⟩,
     ⟨⟨334054459, 509607936⟩, false, 21, 21⟩], 15⟩

theorem row9r4300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1268363026 1934917632 :=
  path (face J) hinv route9r4300 (by decide +kernel)

/-- Row (2,9), `t = 4544 + 6561z`: buyer `1340321554 + 1934917632z`. -/
def route9r4544 : Chain :=
  ⟨⟨1340321554, 1934917632⟩, 15,
    [⟨⟨794264626, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨5515723, 7962624⟩, true, 15, 15⟩,
     ⟨⟨198566164, 286654464⟩, false, 17, 17⟩,
     ⟨⟨836756146, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r4544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1340321554 1934917632 :=
  path (face J) hinv route9r4544 (by decide +kernel)

/-- Row (2,9), `t = 4545 + 6561z`: buyer `1340616466 + 1934917632z`. -/
def route9r4545 : Chain :=
  ⟨⟨1340616466, 1934917632⟩, 15,
    [⟨⟨418470130, 603979776⟩, true, 26, 26⟩,
     ⟨⟨941557780, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨104617522, 150994944⟩, false, 24, 24⟩,
     ⟨⟨297914770, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r4545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1340616466 1934917632 :=
  path (face J) hinv route9r4545 (by decide +kernel)

/-- Row (2,9), `t = 4625 + 6561z`: buyer `1364209426 + 1934917632z`. -/
def route9r4625 : Chain :=
  ⟨⟨1364209426, 1934917632⟩, 15,
    [⟨⟨851669227, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r4625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1364209426 1934917632 :=
  path (face J) hinv route9r4625 (by decide +kernel)

/-- Row (2,9), `t = 4767 + 6561z`: buyer `1406086930 + 1934917632z`. -/
def route9r4767 : Chain :=
  ⟨⟨1406086930, 1934917632⟩, 15,
    [⟨⟨877813147, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r4767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1406086930 1934917632 :=
  path (face J) hinv route9r4767 (by decide +kernel)

/-- Row (2,9), `t = 4979 + 6561z`: buyer `1468608274 + 1934917632z`. -/
def route9r4979 : Chain :=
  ⟨⟨1468608274, 1934917632⟩, 15,
    [⟨⟨580190923, 764411904⟩, true, 20, 20⟩,
     ⟨⟨229211227, 301989888⟩, false, 25, 25⟩,
     ⟨⟨916844914, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r4979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1468608274 1934917632 :=
  path (face J) hinv route9r4979 (by decide +kernel)

/-- Row (2,9), `t = 4994 + 6561z`: buyer `1473031954 + 1934917632z`. -/
def route9r4994 : Chain :=
  ⟨⟨1473031954, 1934917632⟩, 15,
    [⟨⟨689704948, 905969664⟩, true, 25, 25⟩,
     ⟨⟨459803314, 603979776⟩, true, 26, 26⟩,
     ⟨⟨57475378, 75497472⟩, false, 23, 23⟩,
     ⟨⟨258639355, 339738624⟩, false, 22, 22⟩], 15⟩

theorem row9r4994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1473031954 1934917632 :=
  path (face J) hinv route9r4994 (by decide +kernel)

/-- Row (2,9), `t = 5060 + 6561z`: buyer `1492496146 + 1934917632z`. -/
def route9r5060 : Chain :=
  ⟨⟨1492496146, 1934917632⟩, 15,
    [⟨⟨589628107, 764411904⟩, true, 20, 20⟩,
     ⟨⟨931757995, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r5060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1492496146 1934917632 :=
  path (face J) hinv route9r5060 (by decide +kernel)

/-- Row (2,9), `t = 5094 + 6561z`: buyer `1502523154 + 1934917632z`. -/
def route9r5094 : Chain :=
  ⟨⟨1502523154, 1934917632⟩, 15,
    [⟨⟨938017810, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨41736754, 53747712⟩, false, 13, 13⟩,
     ⟨⟨593589394, 764411904⟩, true, 20, 20⟩,
     ⟨⟨333894034, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r5094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1502523154 1934917632 :=
  path (face J) hinv route9r5094 (by decide +kernel)

/-- Row (2,9), `t = 5112 + 6561z`: buyer `1507831570 + 1934917632z`. -/
def route9r5112 : Chain :=
  ⟨⟨1507831570, 1934917632⟩, 15,
    [⟨⟨941331826, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨41884210, 53747712⟩, false, 13, 13⟩,
     ⟨⟨235332955, 301989888⟩, true, 25, 25⟩,
     ⟨⟨335073682, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r5112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1507831570 1934917632 :=
  path (face J) hinv route9r5112 (by decide +kernel)

/-- Row (2,9), `t = 5160 + 6561z`: buyer `1521987346 + 1934917632z`. -/
def route9r5160 : Chain :=
  ⟨⟨1521987346, 1934917632⟩, 15,
    [⟨⟨1352877643, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3131659, 3981312⟩, true, 14, 14⟩,
     ⟨⟨801705394, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨75159883, 95551488⟩, true, 17, 17⟩,
     ⟨⟨56369908, 71663616⟩, false, 15, 15⟩,
     ⟨⟨253664587, 322486272⟩, true, 14, 14⟩,
     ⟨⟨475084603, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r5160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1521987346 1934917632 :=
  path (face J) hinv route9r5160 (by decide +kernel)

/-- Row (2,9), `t = 5193 + 6561z`: buyer `1531719442 + 1934917632z`. -/
def route9r5193 : Chain :=
  ⟨⟨1531719442, 1934917632⟩, 15,
    [⟨⟨956244907, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨340382098, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r5193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1531719442 1934917632 :=
  path (face J) hinv route9r5193 (by decide +kernel)

/-- Row (2,9), `t = 5202 + 6561z`: buyer `1534373650 + 1934917632z`. -/
def route9r5202 : Chain :=
  ⟨⟨1534373650, 1934917632⟩, 15,
    [⟨⟨957901915, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨340971922, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r5202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1534373650 1934917632 :=
  path (face J) hinv route9r5202 (by decide +kernel)

/-- Row (2,9), `t = 5322 + 6561z`: buyer `1569763090 + 1934917632z`. -/
def route9r5322 : Chain :=
  ⟨⟨1569763090, 1934917632⟩, 15,
    [⟨⟨1395344971, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1469993131, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨183749140, 226492416⟩, true, 23, 23⟩,
     ⟨⟨25839730, 31850496⟩, true, 17, 17⟩,
     ⟨⟨826871572, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨244999099, 301989888⟩, true, 25, 25⟩,
     ⟨⟨61249780, 75497472⟩, true, 23, 23⟩,
     ⟨⟨489997684, 603979776⟩, false, 26, 26⟩], 15⟩

theorem row9r5322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1569763090 1934917632 :=
  path (face J) hinv route9r5322 (by decide +kernel)

/-- Row (2,9), `t = 5391 + 6561z`: buyer `1590112018 + 1934917632z`. -/
def route9r5391 : Chain :=
  ⟨⟨1590112018, 1934917632⟩, 15,
    [⟨⟨1489048660, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨124087348, 150994944⟩, false, 24, 24⟩,
     ⟨⟨298145908, 362797056⟩, true, 11, 11⟩,
     ⟨⟨558393076, 679477248⟩, true, 23, 23⟩,
     ⟨⟨353358226, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r5391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1590112018 1934917632 :=
  path (face J) hinv route9r5391 (by decide +kernel)

/-- Row (2,9), `t = 5646 + 6561z`: buyer `1665314578 + 1934917632z`. -/
def route9r5646 : Chain :=
  ⟨⟨1665314578, 1934917632⟩, 15,
    [⟨⟨1480279627, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1039647691, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨877202740, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r5646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1665314578 1934917632 :=
  path (face J) hinv route9r5646 (by decide +kernel)

/-- Row (2,9), `t = 5889 + 6561z`: buyer `1736978194 + 1934917632z`. -/
def route9r5889 : Chain :=
  ⟨⟨1736978194, 1934917632⟩, 15,
    [⟨⟨1543980619, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨542193202, 603979776⟩, true, 26, 26⟩,
     ⟨⟨9530740, 10616832⟩, true, 17, 17⟩,
     ⟨⟨12707659, 14155776⟩, false, 19, 19⟩,
     ⟨⟨914951476, 1019215872⟩, false, 22, 22⟩], 15⟩

theorem row9r5889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1736978194 1934917632 :=
  path (face J) hinv route9r5889 (by decide +kernel)

/-- Row (2,9), `t = 6374 + 6561z`: buyer `1880010514 + 1934917632z`. -/
def route9r6374 : Chain :=
  ⟨⟨1880010514, 1934917632⟩, 15,
    [⟨⟨1173681307, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r6374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1880010514 1934917632 :=
  path (face J) hinv route9r6374 (by decide +kernel)

/-- Row (2,9), `t = 6467 + 6561z`: buyer `1907437330 + 1934917632z`. -/
def route9r6467 : Chain :=
  ⟨⟨1907437330, 1934917632⟩, 15,
    [⟨⟨1004740651, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1004740372, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨595401931, 603979776⟩, false, 26, 26⟩,
     ⟨⟨223275700, 226492416⟩, false, 23, 23⟩], 15⟩

theorem row9r6467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1907437330 1934917632 :=
  path (face J) hinv route9r6467 (by decide +kernel)

/-- Row (2,9), `t = 6507 + 6561z`: buyer `1919233810 + 1934917632z`. -/
def route9r6507 : Chain :=
  ⟨⟨1919233810, 1934917632⟩, 15,
    [⟨⟨1198168219, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨426496402, 429981696⟩, false, 16, 16⟩], 15⟩

theorem row9r6507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1919233810 1934917632 :=
  path (face J) hinv route9r6507 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row9
