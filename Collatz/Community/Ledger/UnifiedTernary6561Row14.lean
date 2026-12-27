import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,14): 85 new classes

Formalizes the 85 new exact face-price Bottom-helper paths of
n-a955d71cb6 on row (2,14) (t list in note.md, mod 6561), each
at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 85 whole ternary progressions only (each 1/6561
of the row parameter, not lifts of the 390 mod-2187 classes,
whose 1170 lifts are excluded; no parent has all three lifts paid
without a mod-2187 certificate): no whole row is closed,
neither callback is discharged, and Collatz itself remains open.
Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Binary overlap not computed, no net coverage
claimed. -/

namespace CollatzConjecture.UnifiedTernary6561Row14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,14), `t = 8 + 6561z`: buyer `77360914 + 61917364224z`. -/
def route14r8 : Chain :=
  ⟨⟨77360914, 61917364224⟩, 20,
    [⟨⟨40749778, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9055540, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨636715, 509607936⟩, false, 21, 21⟩,
     ⟨⟨7640587, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨24148018, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r8_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77360914 61917364224 :=
  path (face J) hinv route14r8 (by decide +kernel)

/-- Row (2,14), `t = 21 + 6561z`: buyer `200044306 + 61917364224z`. -/
def route14r21 : Chain :=
  ⟨⟨200044306, 61917364224⟩, 20,
    [⟨⟨17562187, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨617419, 191102976⟩, false, 18, 18⟩,
     ⟨⟨15610834, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨124886674, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r21_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200044306 61917364224 :=
  path (face J) hinv route14r21 (by decide +kernel)

/-- Row (2,14), `t = 260 + 6561z`: buyer `2455531282 + 61917364224z`. -/
def route14r260 : Chain :=
  ⟨⟨2455531282, 61917364224⟩, 20,
    [⟨⟨766488043, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2455531282 61917364224 :=
  path (face J) hinv route14r260 (by decide +kernel)

/-- Row (2,14), `t = 329 + 6561z`: buyer `3106696978 + 61917364224z`. -/
def route14r329 : Chain :=
  ⟨⟨3106696978, 61917364224⟩, 20,
    [⟨⟨2909243476, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨613668628, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨68185387, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1939495627, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3106696978 61917364224 :=
  path (face J) hinv route14r329 (by decide +kernel)

/-- Row (2,14), `t = 341 + 6561z`: buyer `3219943186 + 61917364224z`. -/
def route14r341 : Chain :=
  ⟨⟨3219943186, 61917364224⟩, 20,
    [⟨⟨254702539, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨636038164, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2484523, 47775744⟩, false, 16, 16⟩,
     ⟨⟨2010193867, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1005097339, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3219943186 61917364224 :=
  path (face J) hinv route14r341 (by decide +kernel)

/-- Row (2,14), `t = 372 + 6561z`: buyer `3512495890 + 61917364224z`. -/
def route14r372 : Chain :=
  ⟨⟨3512495890, 61917364224⟩, 20,
    [⟨⟨274104235, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨173456596, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨3289250836, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3512495890 61917364224 :=
  path (face J) hinv route14r372 (by decide +kernel)

/-- Row (2,14), `t = 516 + 6561z`: buyer `4871450386 + 61917364224z`. -/
def route14r516 : Chain :=
  ⟨⟨4871450386, 61917364224⟩, 20,
    [⟨⟨3041222491, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4871450386 61917364224 :=
  path (face J) hinv route14r516 (by decide +kernel)

/-- Row (2,14), `t = 604 + 6561z`: buyer `5701922578 + 61917364224z`. -/
def route14r604 : Chain :=
  ⟨⟨5701922578, 61917364224⟩, 20,
    [⟨⟨4810997170, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨1334880820, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1779841099, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2002321234, 21743271936⟩, false, 28, 28⟩], 20⟩

theorem row14r604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5701922578 61917364224 :=
  path (face J) hinv route14r604 (by decide +kernel)

/-- Row (2,14), `t = 607 + 6561z`: buyer `5730234130 + 61917364224z`. -/
def route14r607 : Chain :=
  ⟨⟨5730234130, 61917364224⟩, 20,
    [⟨⟨5093541451, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3577356955, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5730234130 61917364224 :=
  path (face J) hinv route14r607 (by decide +kernel)

/-- Row (2,14), `t = 668 + 6561z`: buyer `6305902354 + 61917364224z`. -/
def route14r668 : Chain :=
  ⟨⟨6305902354, 61917364224⟩, 20,
    [⟨⟨207601723, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨3936743794, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6305902354 61917364224 :=
  path (face J) hinv route14r668 (by decide +kernel)

/-- Row (2,14), `t = 698 + 6561z`: buyer `6589017874 + 61917364224z`. -/
def route14r698 : Chain :=
  ⟨⟨6589017874, 61917364224⟩, 20,
    [⟨⟨2603068786, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨488075419, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨578459755, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1542559339, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨4113491419, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6589017874 61917364224 :=
  path (face J) hinv route14r698 (by decide +kernel)

/-- Row (2,14), `t = 789 + 6561z`: buyer `7447801618 + 61917364224z`. -/
def route14r789 : Chain :=
  ⟨⟨7447801618, 61917364224⟩, 20,
    [⟨⟨4649625883, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7447801618 61917364224 :=
  path (face J) hinv route14r789 (by decide +kernel)

/-- Row (2,14), `t = 806 + 6561z`: buyer `7608233746 + 61917364224z`. -/
def route14r806 : Chain :=
  ⟨⟨7608233746, 61917364224⟩, 20,
    [⟨⟨1502860987, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2374891435, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7608233746 61917364224 :=
  path (face J) hinv route14r806 (by decide +kernel)

/-- Row (2,14), `t = 867 + 6561z`: buyer `8183901970 + 61917364224z`. -/
def route14r867 : Chain :=
  ⟨⟨8183901970, 61917364224⟩, 20,
    [⟨⟨2554584850, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2155430971, 16307453952⟩, false, 26, 26⟩], 20⟩

theorem row14r867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8183901970 61917364224 :=
  path (face J) hinv route14r867 (by decide +kernel)

/-- Row (2,14), `t = 881 + 6561z`: buyer `8316022546 + 61917364224z`. -/
def route14r881 : Chain :=
  ⟨⟨8316022546, 61917364224⟩, 20,
    [⟨⟨657810379, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨5191651954, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1039502836, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨2920304242, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨7787477899, 57982058496⟩, true, 31, 31⟩], 20⟩

theorem row14r881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8316022546 61917364224 :=
  path (face J) hinv route14r881 (by decide +kernel)

/-- Row (2,14), `t = 950 + 6561z`: buyer `8967188242 + 61917364224z`. -/
def route14r950 : Chain :=
  ⟨⟨8967188242, 61917364224⟩, 20,
    [⟨⟨1574485723, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨295216075, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1399542868, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8967188242 61917364224 :=
  path (face J) hinv route14r950 (by decide +kernel)

/-- Row (2,14), `t = 989 + 6561z`: buyer `9335238418 + 61917364224z`. -/
def route14r989 : Chain :=
  ⟨⟨9335238418, 61917364224⟩, 20,
    [⟨⟨7876607410, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨6556436299, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8741915083, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4667619250, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨1166904811, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨728492923, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9335238418 61917364224 :=
  path (face J) hinv route14r989 (by decide +kernel)

/-- Row (2,14), `t = 998 + 6561z`: buyer `9420173074 + 61917364224z`. -/
def route14r998 : Chain :=
  ⟨⟨9420173074, 61917364224⟩, 20,
    [⟨⟨2940483835, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9420173074 61917364224 :=
  path (face J) hinv route14r998 (by decide +kernel)

/-- Row (2,14), `t = 1067 + 6561z`: buyer `10071338770 + 61917364224z`. -/
def route14r1067 : Chain :=
  ⟨⟨10071338770, 61917364224⟩, 20,
    [⟨⟨6287487211, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r1067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10071338770 61917364224 :=
  path (face J) hinv route14r1067 (by decide +kernel)

/-- Row (2,14), `t = 1089 + 6561z`: buyer `10278956818 + 61917364224z`. -/
def route14r1089 : Chain :=
  ⟨⟨10278956818, 61917364224⟩, 20,
    [⟨⟨3208551058, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨401068882, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨142763275, 859963392⟩, true, 17, 17⟩,
     ⟨⟨10038043, 60466176⟩, true, 10, 10⟩,
     ⟨⟨3208551067, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r1089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10278956818 61917364224 :=
  path (face J) hinv route14r1089 (by decide +kernel)

/-- Row (2,14), `t = 1139 + 6561z`: buyer `10750816018 + 61917364224z`. -/
def route14r1139 : Chain :=
  ⟨⟨10750816018, 61917364224⟩, 20,
    [⟨⟨3185426962, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨7550641684, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4247236018, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨398178379, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨2123618068, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨3355840756, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r1139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10750816018 61917364224 :=
  path (face J) hinv route14r1139 (by decide +kernel)

/-- Row (2,14), `t = 1188 + 6561z`: buyer `11213238034 + 61917364224z`. -/
def route14r1188 : Chain :=
  ⟨⟨11213238034, 61917364224⟩, 20,
    [⟨⟨886984651, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨830610226, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨7000369300, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r1188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11213238034 61917364224 :=
  path (face J) hinv route14r1188 (by decide +kernel)

/-- Row (2,14), `t = 1279 + 6561z`: buyer `12072021778 + 61917364224z`. -/
def route14r1279 : Chain :=
  ⟨⟨12072021778, 61917364224⟩, 20,
    [⟨⟨7536503755, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨894223819, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1884125908, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7536503764, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r1279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12072021778 61917364224 :=
  path (face J) hinv route14r1279 (by decide +kernel)

/-- Row (2,14), `t = 1406 + 6561z`: buyer `13270544146 + 61917364224z`. -/
def route14r1406 : Chain :=
  ⟨⟨13270544146, 61917364224⟩, 20,
    [⟨⟨3106775764, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨81916939, 382205952⟩, false, 19, 19⟩,
     ⟨⟨8284735378, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r1406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13270544146 61917364224 :=
  path (face J) hinv route14r1406 (by decide +kernel)

/-- Row (2,14), `t = 1544 + 6561z`: buyer `14572875538 + 61917364224z`. -/
def route14r1544 : Chain :=
  ⟨⟨14572875538, 61917364224⟩, 20,
    [⟨⟨4317889042, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨4548887218, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1439296363, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨9097774507, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4548887227, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r1544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14572875538 61917364224 :=
  path (face J) hinv route14r1544 (by decide +kernel)

/-- Row (2,14), `t = 1926 + 6561z`: buyer `18177879826 + 61917364224z`. -/
def route14r1926 : Chain :=
  ⟨⟨18177879826, 61917364224⟩, 20,
    [⟨⟨1795346155, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨7181384626, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨11348360884, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r1926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18177879826 61917364224 :=
  path (face J) hinv route14r1926 (by decide +kernel)

/-- Row (2,14), `t = 2361 + 6561z`: buyer `22283054866 + 61917364224z`. -/
def route14r2361 : Chain :=
  ⟨⟨22283054866, 61917364224⟩, 20,
    [⟨⟨1738900180, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3477800404, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨13911201451, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r2361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22283054866 61917364224 :=
  path (face J) hinv route14r2361 (by decide +kernel)

/-- Row (2,14), `t = 2433 + 6561z`: buyer `22962532114 + 61917364224z`. -/
def route14r2433 : Chain :=
  ⟨⟨22962532114, 61917364224⟩, 20,
    [⟨⟨19374636466, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨8063660107, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7167697876, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r2433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22962532114 61917364224 :=
  path (face J) hinv route14r2433 (by decide +kernel)

/-- Row (2,14), `t = 2452 + 6561z`: buyer `23141838610 + 61917364224z`. -/
def route14r2452 : Chain :=
  ⟨⟨23141838610, 61917364224⟩, 20,
    [⟨⟨14447335915, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r2452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23141838610 61917364224 :=
  path (face J) hinv route14r2452 (by decide +kernel)

/-- Row (2,14), `t = 2524 + 6561z`: buyer `23821315858 + 61917364224z`. -/
def route14r2524 : Chain :=
  ⟨⟨23821315858, 61917364224⟩, 20,
    [⟨⟨21174502987, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1394205931, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨5169556, 13436928⟩, true, 11, 11⟩,
     ⟨⟨7435765108, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r2524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23821315858 61917364224 :=
  path (face J) hinv route14r2524 (by decide +kernel)

/-- Row (2,14), `t = 2559 + 6561z`: buyer `24151617298 + 61917364224z`. -/
def route14r2559 : Chain :=
  ⟨⟨24151617298, 61917364224⟩, 20,
    [⟨⟨1910430667, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨3769433947, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15077735794, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1192672468, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨22616603668, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r2559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24151617298 61917364224 :=
  path (face J) hinv route14r2559 (by decide +kernel)

/-- Row (2,14), `t = 2600 + 6561z`: buyer `24538541842 + 61917364224z`. -/
def route14r2600 : Chain :=
  ⟨⟨24538541842, 61917364224⟩, 20,
    [⟨⟨1941037003, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨15319290898, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17234202034, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5744734075, 14495514624⟩, false, 29, 29⟩], 20⟩

theorem row14r2600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24538541842 61917364224 :=
  path (face J) hinv route14r2600 (by decide +kernel)

/-- Row (2,14), `t = 2687 + 6561z`: buyer `25359576850 + 61917364224z`. -/
def route14r2687 : Chain :=
  ⟨⟨25359576850, 61917364224⟩, 20,
    [⟨⟨15027897394, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1484236747, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨3756974356, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨7915929490, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r2687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25359576850 61917364224 :=
  path (face J) hinv route14r2687 (by decide +kernel)

/-- Row (2,14), `t = 2730 + 6561z`: buyer `25765375762 + 61917364224z`. -/
def route14r2730 : Chain :=
  ⟨⟨25765375762, 61917364224⟩, 20,
    [⟨⟨13571885170, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨16085197243, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r2730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25765375762 61917364224 :=
  path (face J) hinv route14r2730 (by decide +kernel)

/-- Row (2,14), `t = 2791 + 6561z`: buyer `26341043986 + 61917364224z`. -/
def route14r2791 : Chain :=
  ⟨⟨26341043986, 61917364224⟩, 20,
    [⟨⟨22225255858, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨6166719028, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4111145812, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨731695636, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨16444584082, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9250078546, 21743271936⟩, false, 28, 28⟩], 20⟩

theorem row14r2791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26341043986 61917364224 :=
  path (face J) hinv route14r2791 (by decide +kernel)

/-- Row (2,14), `t = 2832 + 6561z`: buyer `26727968530 + 61917364224z`. -/
def route14r2832 : Chain :=
  ⟨⟨26727968530, 61917364224⟩, 20,
    [⟨⟨2114224075, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨16686139186, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4171534795, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨25029208756, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r2832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26727968530 61917364224 :=
  path (face J) hinv route14r2832 (by decide +kernel)

/-- Row (2,14), `t = 2843 + 6561z`: buyer `26831777554 + 61917364224z`. -/
def route14r2843 : Chain :=
  ⟨⟨26831777554, 61917364224⟩, 20,
    [⟨⟨4711203739, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4187736523, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9422407531, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2650052107, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨4187736658, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r2843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26831777554 61917364224 :=
  path (face J) hinv route14r2843 (by decide +kernel)

/-- Row (2,14), `t = 3054 + 6561z`: buyer `28823023378 + 61917364224z`. -/
def route14r3054 : Chain :=
  ⟨⟨28823023378, 61917364224⟩, 20,
    [⟨⟨17994071611, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17994071755, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7591248955, 16307453952⟩, false, 26, 26⟩], 20⟩

theorem row14r3054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28823023378 61917364224 :=
  path (face J) hinv route14r3054 (by decide +kernel)

/-- Row (2,14), `t = 3266 + 6561z`: buyer `30823706386 + 61917364224z`. -/
def route14r3266 : Chain :=
  ⟨⟨30823706386, 61917364224⟩, 20,
    [⟨⟨19243088146, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r3266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30823706386 61917364224 :=
  path (face J) hinv route14r3266 (by decide +kernel)

/-- Row (2,14), `t = 3297 + 6561z`: buyer `31116259090 + 61917364224z`. -/
def route14r3297 : Chain :=
  ⟨⟨31116259090, 61917364224⟩, 20,
    [⟨⟨2461344715, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨19425727387, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6914724274, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨384151339, 764411904⟩, true, 20, 20⟩,
     ⟨⟨8195228731, 16307453952⟩, false, 26, 26⟩], 20⟩

theorem row14r3297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31116259090 61917364224 :=
  path (face J) hinv route14r3297 (by decide +kernel)

/-- Row (2,14), `t = 3377 + 6561z`: buyer `31871233810 + 61917364224z`. -/
def route14r3377 : Chain :=
  ⟨⟨31871233810, 61917364224⟩, 20,
    [⟨⟨19897054363, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r3377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31871233810 61917364224 :=
  path (face J) hinv route14r3377 (by decide +kernel)

/-- Row (2,14), `t = 3434 + 6561z`: buyer `32409153298 + 61917364224z`. -/
def route14r3434 : Chain :=
  ⟨⟨32409153298, 61917364224⟩, 20,
    [⟨⟨10116437419, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨100028251, 191102976⟩, true, 18, 18⟩,
     ⟨⟨5690496052, 10871635968⟩, false, 27, 27⟩], 20⟩

theorem row14r3434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32409153298 61917364224 :=
  path (face J) hinv route14r3434 (by decide +kernel)

/-- Row (2,14), `t = 3473 + 6561z`: buyer `32777203474 + 61917364224z`. -/
def route14r3473 : Chain :=
  ⟨⟨32777203474, 61917364224⟩, 20,
    [⟨⟨20462646763, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r3473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32777203474 61917364224 :=
  path (face J) hinv route14r3473 (by decide +kernel)

/-- Row (2,14), `t = 3746 + 6561z`: buyer `35353554706 + 61917364224z`. -/
def route14r3746 : Chain :=
  ⟨⟨35353554706, 61917364224⟩, 20,
    [⟨⟨13966836427, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨22071050155, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r3746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35353554706 61917364224 :=
  path (face J) hinv route14r3746 (by decide +kernel)

/-- Row (2,14), `t = 3776 + 6561z`: buyer `35636670226 + 61917364224z`. -/
def route14r3776 : Chain :=
  ⟨⟨35636670226, 61917364224⟩, 20,
    [⟨⟨14078684530, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4171462066, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨22247797780, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r3776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35636670226 61917364224 :=
  path (face J) hinv route14r3776 (by decide +kernel)

/-- Row (2,14), `t = 3818 + 6561z`: buyer `36033031954 + 61917364224z`. -/
def route14r3818 : Chain :=
  ⟨⟨36033031954, 61917364224⟩, 20,
    [⟨⟨2850269131, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨5338226962, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨22495244491, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11247622228, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r3818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36033031954 61917364224 :=
  path (face J) hinv route14r3818 (by decide +kernel)

/-- Row (2,14), `t = 3867 + 6561z`: buyer `36495453970 + 61917364224z`. -/
def route14r3867 : Chain :=
  ⟨⟨36495453970, 61917364224⟩, 20,
    [⟨⟨30793039282, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨22783932235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22783932244, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r3867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36495453970 61917364224 :=
  path (face J) hinv route14r3867 (by decide +kernel)

/-- Row (2,14), `t = 3944 + 6561z`: buyer `37222117138 + 61917364224z`. -/
def route14r3944 : Chain :=
  ⟨⟨37222117138, 61917364224⟩, 20,
    [⟨⟨2944327627, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨5809396123, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7352516971, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨5809396114, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨34856376724, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r3944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37222117138 61917364224 :=
  path (face J) hinv route14r3944 (by decide +kernel)

/-- Row (2,14), `t = 3981 + 6561z`: buyer `37571292946 + 61917364224z`. -/
def route14r3981 : Chain :=
  ⟨⟨37571292946, 61917364224⟩, 20,
    [⟨⟨9895319947, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨11727786610, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r3981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37571292946 61917364224 :=
  path (face J) hinv route14r3981 (by decide +kernel)

/-- Row (2,14), `t = 4046 + 6561z`: buyer `38184709906 + 61917364224z`. -/
def route14r4046 : Chain :=
  ⟨⟨38184709906, 61917364224⟩, 20,
    [⟨⟨7542658747, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨20113756660, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5959631602, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r4046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38184709906 61917364224 :=
  path (face J) hinv route14r4046 (by decide +kernel)

/-- Row (2,14), `t = 4072 + 6561z`: buyer `38430076690 + 61917364224z`. -/
def route14r4072 : Chain :=
  ⟨⟨38430076690, 61917364224⟩, 20,
    [⟨⟨35987561515, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨11995853842, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r4072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38430076690 61917364224 :=
  path (face J) hinv route14r4072 (by decide +kernel)

/-- Row (2,14), `t = 4115 + 6561z`: buyer `38835875602 + 61917364224z`. -/
def route14r4115 : Chain :=
  ⟨⟨38835875602, 61917364224⟩, 20,
    [⟨⟨3071978443, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨17260389163, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨16383885076, 26121388032⟩, true, 14, 14⟩,
     ⟨⟨852364891, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨24245045947, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38835875602 61917364224 :=
  path (face J) hinv route14r4115 (by decide +kernel)

/-- Row (2,14), `t = 4211 + 6561z`: buyer `39741845266 + 61917364224z`. -/
def route14r4211 : Chain :=
  ⟨⟨39741845266, 61917364224⟩, 20,
    [⟨⟨3143642059, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨37215957547, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨24810638347, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39741845266 61917364224 :=
  path (face J) hinv route14r4211 (by decide +kernel)

/-- Row (2,14), `t = 4223 + 6561z`: buyer `39855091474 + 61917364224z`. -/
def route14r4223 : Chain :=
  ⟨⟨39855091474, 61917364224⟩, 20,
    [⟨⟨3152600011, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨17713373995, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨16813866772, 26121388032⟩, true, 14, 14⟩,
     ⟨⟨6220334251, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12440668699, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r4223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39855091474 61917364224 :=
  path (face J) hinv route14r4223 (by decide +kernel)

/-- Row (2,14), `t = 4302 + 6561z`: buyer `40600629010 + 61917364224z`. -/
def route14r4302 : Chain :=
  ⟨⟨40600629010, 61917364224⟩, 20,
    [⟨⟨7128779851, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨38020159252, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨25346772811, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40600629010 61917364224 :=
  path (face J) hinv route14r4302 (by decide +kernel)

/-- Row (2,14), `t = 4460 + 6561z`: buyer `42091704082 + 61917364224z`. -/
def route14r4460 : Chain :=
  ⟨⟨42091704082, 61917364224⟩, 20,
    [⟨⟨3329519563, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨26277643666, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14781174292, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨41105179, 60466176⟩, true, 10, 10⟩,
     ⟨⟨39416465458, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r4460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42091704082 61917364224 :=
  path (face J) hinv route14r4460 (by decide +kernel)

/-- Row (2,14), `t = 4550 + 6561z`: buyer `42941050642 + 61917364224z`. -/
def route14r4550 : Chain :=
  ⟨⟨42941050642, 61917364224⟩, 20,
    [⟨⟨25446548530, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨176712139, 254803968⟩, true, 20, 20⟩,
     ⟨⟨6361637140, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨26807886514, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42941050642 61917364224 :=
  path (face J) hinv route14r4550 (by decide +kernel)

/-- Row (2,14), `t = 4580 + 6561z`: buyer `43224166162 + 61917364224z`. -/
def route14r4580 : Chain :=
  ⟨⟨43224166162, 61917364224⟩, 20,
    [⟨⟨26984634139, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r4580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43224166162 61917364224 :=
  path (face J) hinv route14r4580 (by decide +kernel)

/-- Row (2,14), `t = 4605 + 6561z`: buyer `43460095762 + 61917364224z`. -/
def route14r4605 : Chain :=
  ⟨⟨43460095762, 61917364224⟩, 20,
    [⟨⟨3437761483, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨1907713396, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨27131923828, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43460095762 61917364224 :=
  path (face J) hinv route14r4605 (by decide +kernel)

/-- Row (2,14), `t = 4641 + 6561z`: buyer `43799834386 + 61917364224z`. -/
def route14r4641 : Chain :=
  ⟨⟨43799834386, 61917364224⟩, 20,
    [⟨⟨30762023572, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨6836005234, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨27344020978, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43799834386 61917364224 :=
  path (face J) hinv route14r4641 (by decide +kernel)

/-- Row (2,14), `t = 4671 + 6561z`: buyer `44082949906 + 61917364224z`. -/
def route14r4671 : Chain :=
  ⟨⟨44082949906, 61917364224⟩, 20,
    [⟨⟨27520768603, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44082949906 61917364224 :=
  path (face J) hinv route14r4671 (by decide +kernel)

/-- Row (2,14), `t = 4762 + 6561z`: buyer `44941733650 + 61917364224z`. -/
def route14r4762 : Chain :=
  ⟨⟨44941733650, 61917364224⟩, 20,
    [⟨⟨28056903067, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44941733650 61917364224 :=
  path (face J) hinv route14r4762 (by decide +kernel)

/-- Row (2,14), `t = 4823 + 6561z`: buyer `45517401874 + 61917364224z`. -/
def route14r4823 : Chain :=
  ⟨⟨45517401874, 61917364224⟩, 20,
    [⟨⟨7104072475, 9663676416⟩, true, 30, 30⟩], 20⟩

theorem row14r4823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45517401874 61917364224 :=
  path (face J) hinv route14r4823 (by decide +kernel)

/-- Row (2,14), `t = 4883 + 6561z`: buyer `46083632914 + 61917364224z`. -/
def route14r4883 : Chain :=
  ⟨⟨46083632914, 61917364224⟩, 20,
    [⟨⟨3645287371, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨7192446292, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨674292628, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1798111666, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨16183003924, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨45003547, 60466176⟩, true, 10, 10⟩,
     ⟨⟨8091502075, 10871635968⟩, false, 27, 27⟩], 20⟩

theorem row14r4883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46083632914 61917364224 :=
  path (face J) hinv route14r4883 (by decide +kernel)

/-- Row (2,14), `t = 4923 + 6561z`: buyer `46461120274 + 61917364224z`. -/
def route14r4923 : Chain :=
  ⟨⟨46461120274, 61917364224⟩, 20,
    [⟨⟨4588752619, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨215097778, 286654464⟩, true, 17, 17⟩,
     ⟨⟨7251362164, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r4923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46461120274 61917364224 :=
  path (face J) hinv route14r4923 (by decide +kernel)

/-- Row (2,14), `t = 4949 + 6561z`: buyer `46706487058 + 61917364224z`. -/
def route14r4949 : Chain :=
  ⟨⟨46706487058, 61917364224⟩, 20,
    [⟨⟨12301297003, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7289657524, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨29158629931, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46706487058 61917364224 :=
  path (face J) hinv route14r4949 (by decide +kernel)

/-- Row (2,14), `t = 5021 + 6561z`: buyer `47385964306 + 61917364224z`. -/
def route14r5021 : Chain :=
  ⟨⟨47385964306, 61917364224⟩, 20,
    [⟨⟨3748303819, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨8320169323, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨33280677298, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3120063499, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨44374236436, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨14791412116, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r5021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47385964306 61917364224 :=
  path (face J) hinv route14r5021 (by decide +kernel)

/-- Row (2,14), `t = 5112 + 6561z`: buyer `48244748050 + 61917364224z`. -/
def route14r5112 : Chain :=
  ⟨⟨48244748050, 61917364224⟩, 20,
    [⟨⟨15059479339, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1411826194, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨33883828786, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8470957204, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨15059479348, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r5112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48244748050 61917364224 :=
  path (face J) hinv route14r5112 (by decide +kernel)

/-- Row (2,14), `t = 5252 + 6561z`: buyer `49565953810 + 61917364224z`. -/
def route14r5252 : Chain :=
  ⟨⟨49565953810, 61917364224⟩, 20,
    [⟨⟨41821273522, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨30943780939, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30943780948, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r5252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49565953810 61917364224 :=
  path (face J) hinv route14r5252 (by decide +kernel)

/-- Row (2,14), `t = 5379 + 6561z`: buyer `50764476178 + 61917364224z`. -/
def route14r5379 : Chain :=
  ⟨⟨50764476178, 61917364224⟩, 20,
    [⟨⟨4015549387, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨20055101716, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6685033906, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨31692012562, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r5379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50764476178 61917364224 :=
  path (face J) hinv route14r5379 (by decide +kernel)

/-- Row (2,14), `t = 5426 + 6561z`: buyer `51208023826 + 61917364224z`. -/
def route14r5426 : Chain :=
  ⟨⟨51208023826, 61917364224⟩, 20,
    [⟨⟨4050634699, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨4495628980, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨47953376299, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨11988343666, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨15984458587, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r5426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51208023826 61917364224 :=
  path (face J) hinv route14r5426 (by decide +kernel)

/-- Row (2,14), `t = 5517 + 6561z`: buyer `52066807570 + 61917364224z`. -/
def route14r5517 : Chain :=
  ⟨⟨52066807570, 61917364224⟩, 20,
    [⟨⟨16252525810, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨30854404468, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨13713068692, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨32505051691, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨16252525819, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r5517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52066807570 61917364224 :=
  path (face J) hinv route14r5517 (by decide +kernel)

/-- Row (2,14), `t = 5561 + 6561z`: buyer `52482043666 + 61917364224z`. -/
def route14r5561 : Chain :=
  ⟨⟨52482043666, 61917364224⟩, 20,
    [⟨⟨18429908338, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4095535186, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r5561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52482043666 61917364224 :=
  path (face J) hinv route14r5561 (by decide +kernel)

/-- Row (2,14), `t = 5642 + 6561z`: buyer `53246455570 + 61917364224z`. -/
def route14r5642 : Chain :=
  ⟨⟨53246455570, 61917364224⟩, 20,
    [⟨⟨4211877835, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨28047515707, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨6655806955, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨26623227826, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨7011878923, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8310375019, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r5642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53246455570 61917364224 :=
  path (face J) hinv route14r5642 (by decide +kernel)

/-- Row (2,14), `t = 5687 + 6561z`: buyer `53671128850 + 61917364224z`. -/
def route14r5687 : Chain :=
  ⟨⟨53671128850, 61917364224⟩, 20,
    [⟨⟨4245470155, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨10601704468, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2094163858, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨16753310866, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33506621515, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r5687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53671128850 61917364224 :=
  path (face J) hinv route14r5687 (by decide +kernel)

/-- Row (2,14), `t = 5783 + 6561z`: buyer `54577098514 + 61917364224z`. -/
def route14r5783 : Chain :=
  ⟨⟨54577098514, 61917364224⟩, 20,
    [⟨⟨34072213915, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r5783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54577098514 61917364224 :=
  path (face J) hinv route14r5783 (by decide +kernel)

/-- Row (2,14), `t = 5899 + 6561z`: buyer `55671811858 + 61917364224z`. -/
def route14r5899 : Chain :=
  ⟨⟨55671811858, 61917364224⟩, 20,
    [⟨⟨49486054987, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5498450452, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨6516681940, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨34755638068, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r5899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55671811858 61917364224 :=
  path (face J) hinv route14r5899 (by decide +kernel)

/-- Row (2,14), `t = 5930 + 6561z`: buyer `55964364562 + 61917364224z`. -/
def route14r5930 : Chain :=
  ⟨⟨55964364562, 61917364224⟩, 20,
    [⟨⟨19652780971, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨49746102283, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4145508523, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4367284660, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r5930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55964364562 61917364224 :=
  path (face J) hinv route14r5930 (by decide +kernel)

/-- Row (2,14), `t = 6056 + 6561z`: buyer `57153449746 + 61917364224z`. -/
def route14r6056 : Chain :=
  ⟨⟨57153449746, 61917364224⟩, 20,
    [⟨⟨35680617307, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r6056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57153449746 61917364224 :=
  path (face J) hinv route14r6056 (by decide +kernel)

/-- Row (2,14), `t = 6081 + 6561z`: buyer `57389379346 + 61917364224z`. -/
def route14r6081 : Chain :=
  ⟨⟨57389379346, 61917364224⟩, 20,
    [⟨⟨20153197684, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨35827906996, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r6081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57389379346 61917364224 :=
  path (face J) hinv route14r6081 (by decide +kernel)

/-- Row (2,14), `t = 6164 + 6561z`: buyer `58172665618 + 61917364224z`. -/
def route14r6164 : Chain :=
  ⟨⟨58172665618, 61917364224⟩, 20,
    [⟨⟨15321195883, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨18158454379, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r6164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58172665618 61917364224 :=
  path (face J) hinv route14r6164 (by decide +kernel)

/-- Row (2,14), `t = 6308 + 6561z`: buyer `59531620114 + 61917364224z`. -/
def route14r6308 : Chain :=
  ⟨⟨59531620114, 61917364224⟩, 20,
    [⟨⟨5226369940, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨9291324340, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r6308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59531620114 61917364224 :=
  path (face J) hinv route14r6308 (by decide +kernel)

/-- Row (2,14), `t = 6445 + 6561z`: buyer `60824514322 + 61917364224z`. -/
def route14r6445 : Chain :=
  ⟨⟨60824514322, 61917364224⟩, 20,
    [⟨⟨4811314123, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨6758279371, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2002453147, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨37972444852, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r6445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60824514322 61917364224 :=
  path (face J) hinv route14r6445 (by decide +kernel)

/-- Row (2,14), `t = 6455 + 6561z`: buyer `60918886162 + 61917364224z`. -/
def route14r6455 : Chain :=
  ⟨⟨60918886162, 61917364224⟩, 20,
    [⟨⟨42785280811, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨59491099, 60466176⟩, false, 10, 10⟩,
     ⟨⟨4753920052, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨38031360724, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r6455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60918886162 61917364224 :=
  path (face J) hinv route14r6455 (by decide +kernel)

/-- Row (2,14), `t = 6497 + 6561z`: buyer `61315247890 + 61917364224z`. -/
def route14r6497 : Chain :=
  ⟨⟨61315247890, 61917364224⟩, 20,
    [⟨⟨10765914580, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4784850955, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨19139403700, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r6497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61315247890 61917364224 :=
  path (face J) hinv route14r6497 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row14
