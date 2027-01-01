import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,7): 23 new classes

Formalizes the 23 new exact face-price Bottom-helper paths of
n-42e040ca88 on row (2,7) (t = 3855, 8911, 17037, 21375, 24287,
26022, 26055, 28017, 30366, 33062, 34569, 34932, 41574, 42066,
43605, 43707, 45705, 46670, 50049, 52259, 55725, 57315, 58827
mod 59049), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 23 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 43 mod-19683 classes,
whose 129 lifts are excluded; no parent has all three lifts paid
without a mod-19683 certificate): no whole row is closed, neither
callback is discharged, and Collatz itself remains open. Unified
Height-1 alone would not prove Collatz; other Bottom floors
remain. Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row7
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,7), `t = 3855 + 59049z`: buyer `284278546 + 4353564672z`. -/
def route7r3855 : Chain :=
  ⟨⟨284278546, 4353564672⟩, 13,
    [⟨⟨168461362, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨157754395, 2415919104⟩, true, 28, 28⟩], 13⟩

theorem row7r3855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284278546 4353564672 :=
  path (face J) hinv route7r3855 (by decide +kernel)

/-- Row (2,7), `t = 8911 + 59049z`: buyer `657047314 + 4353564672z`. -/
def route7r8911 : Chain :=
  ⟨⟨657047314, 4353564672⟩, 13,
    [⟨⟨584042059, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨205095700, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨364614580, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r8911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 657047314 4353564672 :=
  path (face J) hinv route7r8911 (by decide +kernel)

/-- Row (2,7), `t = 17037 + 59049z`: buyer `1256161042 + 4353564672z`. -/
def route7r17037 : Chain :=
  ⟨⟨1256161042, 4353564672⟩, 13,
    [⟨⟨784215154, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1045620235, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨174270034, 603979776⟩, false, 26, 26⟩], 13⟩

theorem row7r17037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1256161042 4353564672 :=
  path (face J) hinv route7r17037 (by decide +kernel)

/-- Row (2,7), `t = 21375 + 59049z`: buyer `1575993106 + 4353564672z`. -/
def route7r21375 : Chain :=
  ⟨⟨1575993106, 4353564672⟩, 13,
    [⟨⟨830152747, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨81990379, 226492416⟩, true, 23, 23⟩,
     ⟨⟨122985586, 339738624⟩, true, 22, 22⟩,
     ⟨⟨874564210, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r21375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1575993106 4353564672 :=
  path (face J) hinv route7r21375 (by decide +kernel)

/-- Row (2,7), `t = 24287 + 59049z`: buyer `1790689042 + 4353564672z`. -/
def route7r24287 : Chain :=
  ⟨⟨1790689042, 4353564672⟩, 13,
    [⟨⟨628829074, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨993705202, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r24287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1790689042 4353564672 :=
  path (face J) hinv route7r24287 (by decide +kernel)

/-- Row (2,7), `t = 26022 + 59049z`: buyer `1918607122 + 4353564672z`. -/
def route7r26022 : Chain :=
  ⟨⟨1918607122, 4353564672⟩, 13,
    [⟨⟨133086331, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1197776980, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r26022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1918607122 4353564672 :=
  path (face J) hinv route7r26022 (by decide +kernel)

/-- Row (2,7), `t = 26055 + 59049z`: buyer `1921040146 + 4353564672z`. -/
def route7r26055 : Chain :=
  ⟨⟨1921040146, 4353564672⟩, 13,
    [⟨⟨674603947, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨74955979, 169869312⟩, false, 21, 21⟩,
     ⟨⟨126488242, 286654464⟩, false, 17, 17⟩,
     ⟨⟨533020402, 1207959552⟩, false, 27, 27⟩], 13⟩

theorem row7r26055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1921040146 4353564672 :=
  path (face J) hinv route7r26055 (by decide +kernel)

/-- Row (2,7), `t = 28017 + 59049z`: buyer `2065694482 + 4353564672z`. -/
def route7r28017 : Chain :=
  ⟨⟨2065694482, 4353564672⟩, 13,
    [⟨⟨1450803259, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨725401675, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1146313684, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r28017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2065694482 4353564672 :=
  path (face J) hinv route7r28017 (by decide +kernel)

/-- Row (2,7), `t = 30366 + 59049z`: buyer `2238881554 + 4353564672z`. -/
def route7r30366 : Chain :=
  ⟨⟨2238881554, 4353564672⟩, 13,
    [⟨⟨1179328555, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨621209908, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨931814875, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨232953787, 452984832⟩, false, 24, 24⟩,
     ⟨⟨931815154, 1811939328⟩, false, 26, 26⟩], 13⟩

theorem row7r30366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2238881554 4353564672 :=
  path (face J) hinv route7r30366 (by decide +kernel)

/-- Row (2,7), `t = 33062 + 59049z`: buyer `2437652242 + 4353564672z`. -/
def route7r33062 : Chain :=
  ⟨⟨2437652242, 4353564672⟩, 13,
    [⟨⟨1284030811, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1218826162, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨95113396, 169869312⟩, true, 21, 21⟩,
     ⟨⟨676361908, 1207959552⟩, false, 27, 27⟩], 13⟩

theorem row7r33062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2437652242 4353564672 :=
  path (face J) hinv route7r33062 (by decide +kernel)

/-- Row (2,7), `t = 34569 + 59049z`: buyer `2548760338 + 4353564672z`. -/
def route7r34569 : Chain :=
  ⟨⟨2548760338, 4353564672⟩, 13,
    [⟨⟨447518962, 764411904⟩, true, 20, 20⟩,
     ⟨⟨530392843, 905969664⟩, false, 25, 25⟩,
     ⟨⟨2386767700, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨795589291, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1414380916, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r34569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2548760338 4353564672 :=
  path (face J) hinv route7r34569 (by decide +kernel)

/-- Row (2,7), `t = 34932 + 59049z`: buyer `2575523602 + 4353564672z`. -/
def route7r34932 : Chain :=
  ⟨⟨2575523602, 4353564672⟩, 13,
    [⟨⟨1526236210, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨226109044, 382205952⟩, false, 19, 19⟩,
     ⟨⟨267981067, 452984832⟩, true, 24, 24⟩,
     ⟨⟨381559060, 644972544⟩, false, 15, 15⟩,
     ⟨⟨1429232626, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r34932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2575523602 4353564672 :=
  path (face J) hinv route7r34932 (by decide +kernel)

/-- Row (2,7), `t = 41574 + 59049z`: buyer `3065224978 + 4353564672z`. -/
def route7r41574 : Chain :=
  ⟨⟨3065224978, 4353564672⟩, 13,
    [⟨⟨1816429618, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨227053684, 322486272⟩, false, 14, 14⟩,
     ⟨⟨85145131, 120932352⟩, true, 11, 11⟩,
     ⟨⟨425245492, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1700982100, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r41574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3065224978 4353564672 :=
  path (face J) hinv route7r41574 (by decide +kernel)

/-- Row (2,7), `t = 42066 + 59049z`: buyer `3101499154 + 4353564672z`. -/
def route7r42066 : Chain :=
  ⟨⟨3101499154, 4353564672⟩, 13,
    [⟨⟨2904375979, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨26892370, 37748736⟩, true, 22, 22⟩,
     ⟨⟨3190843, 4478976⟩, false, 11, 11⟩,
     ⟨⟨645416884, 905969664⟩, false, 25, 25⟩], 13⟩

theorem row7r42066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3101499154 4353564672 :=
  path (face J) hinv route7r42066 (by decide +kernel)

/-- Row (2,7), `t = 43605 + 59049z`: buyer `3214966546 + 4353564672z`. -/
def route7r43605 : Chain :=
  ⟨⟨3214966546, 4353564672⟩, 13,
    [⟨⟨2007087787, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨20907163, 28311552⟩, true, 20, 20⟩,
     ⟨⟨892039060, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨83628667, 113246208⟩, false, 22, 22⟩,
     ⟨⟨446019508, 603979776⟩, false, 26, 26⟩], 13⟩

theorem row7r43605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3214966546 4353564672 :=
  path (face J) hinv route7r43605 (by decide +kernel)

/-- Row (2,7), `t = 43707 + 59049z`: buyer `3222486802 + 4353564672z`. -/
def route7r43707 : Chain :=
  ⟨⟨3222486802, 4353564672⟩, 13,
    [⟨⟨1909621810, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨238702708, 322486272⟩, false, 14, 14⟩,
     ⟨⟨89513515, 120932352⟩, true, 11, 11⟩,
     ⟨⟨1243243, 1679616⟩, true, 8, 8⟩,
     ⟨⟨894125620, 1207959552⟩, false, 27, 27⟩], 13⟩

theorem row7r43707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3222486802 4353564672 :=
  path (face J) hinv route7r43707 (by decide +kernel)

/-- Row (2,7), `t = 45705 + 59049z`: buyer `3369795346 + 4353564672z`. -/
def route7r45705 : Chain :=
  ⟨⟨3369795346, 4353564672⟩, 13,
    [⟨⟨1996915762, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨29218699, 37748736⟩, false, 22, 22⟩,
     ⟨⟨788905099, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨3155620402, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2103746644, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r45705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3369795346 4353564672 :=
  path (face J) hinv route7r45705 (by decide +kernel)

/-- Row (2,7), `t = 46670 + 59049z`: buyer `3440942866 + 4353564672z`. -/
def route7r46670 : Chain :=
  ⟨⟨3440942866, 4353564672⟩, 13,
    [⟨⟨1812513115, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨238684843, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1909478836, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r46670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3440942866 4353564672 :=
  path (face J) hinv route7r46670 (by decide +kernel)

/-- Row (2,7), `t = 50049 + 59049z`: buyer `3690069778 + 4353564672z`. -/
def route7r50049 : Chain :=
  ⟨⟨3690069778, 4353564672⟩, 13,
    [⟨⟨1943740459, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1023863284, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1535794930, 1811939328⟩, false, 26, 26⟩], 13⟩

theorem row7r50049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3690069778 4353564672 :=
  path (face J) hinv route7r50049 (by decide +kernel)

/-- Row (2,7), `t = 52259 + 59049z`: buyer `3853008658 + 4353564672z`. -/
def route7r52259 : Chain :=
  ⟨⟨3853008658, 4353564672⟩, 13,
    [⟨⟨2029568347, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨2138146075, 2415919104⟩, true, 28, 28⟩], 13⟩

theorem row7r52259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3853008658 4353564672 :=
  path (face J) hinv route7r52259 (by decide +kernel)

/-- Row (2,7), `t = 55725 + 59049z`: buyer `4108549906 + 4353564672z`. -/
def route7r55725 : Chain :=
  ⟨⟨4108549906, 4353564672⟩, 13,
    [⟨⟨1082087218, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1139976667, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3419929972, 3623878656⟩, false, 27, 27⟩], 13⟩

theorem row7r55725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4108549906 4353564672 :=
  path (face J) hinv route7r55725 (by decide +kernel)

/-- Row (2,7), `t = 57315 + 59049z`: buyer `4225777426 + 4353564672z`. -/
def route7r57315 : Chain :=
  ⟨⟨4225777426, 4353564672⟩, 13,
    [⟨⟨2504164402, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨41220811, 42467328⟩, true, 19, 19⟩,
     ⟨⟨2504164564, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨586251604, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2345006260, 2415919104⟩, false, 28, 28⟩], 13⟩

theorem row7r57315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4225777426 4353564672 :=
  path (face J) hinv route7r57315 (by decide +kernel)

/-- Row (2,7), `t = 58827 + 59049z`: buyer `4337254162 + 4353564672z`. -/
def route7r58827 : Chain :=
  ⟨⟨4337254162, 4353564672⟩, 13,
    [⟨⟨2570224690, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨601716916, 603979776⟩, false, 26, 26⟩,
     ⟨⟨63462331, 63700992⟩, true, 18, 18⟩,
     ⟨⟨507698731, 509607936⟩, true, 21, 21⟩,
     ⟨⟨2707726420, 2717908992⟩, false, 25, 25⟩], 13⟩

theorem row7r58827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4337254162 4353564672 :=
  path (face J) hinv route7r58827 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row7
