import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-2187 lines on row (2,14): 45 new classes

Formalizes the 45 new exact face-price Bottom-helper paths of
n-65b3327148 on row (2,14) at `t = 47, 62, 138, 170, 261, 306, 352, 400, 463, 487, 507, 518, 552, 579, 662, 670, 675, 701, 753, 864, 888, 980, 1009, 1070, 1071, 1154, 1202, 1309, 1356, 1373, 1472, 1562, 1616, 1646, 1691, 1710, 1808, 1833, 1892, 1964, 1967, 1976, 2060, 2111, 2186 (mod 2187)`, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
45 whole ternary progressions only (each 1/2187 of the row
parameter, not lifts of the mod-729 classes, which are excluded):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. Row (2,15) mod 2187 is not
included. -/

namespace CollatzConjecture.UnifiedTernary2187Row14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,14), `t = 47 + 2187z`: buyer `445411090 + 20639121408z`. -/
def route14r47 : Chain :=
  ⟨⟨445411090, 20639121408⟩, 20,
    [⟨⟨43991218, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨208550962, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r47_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 445411090 20639121408 :=
  path (face J) hinv route14r47 (by decide +kernel)

/-- Row (2,14), `t = 62 + 2187z`: buyer `586968850 + 20639121408z`. -/
def route14r62 : Chain :=
  ⟨⟨586968850, 20639121408⟩, 20,
    [⟨⟨103061746, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨549662644, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r62_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 586968850 20639121408 :=
  path (face J) hinv route14r62 (by decide +kernel)

/-- Row (2,14), `t = 138 + 2187z`: buyer `1304194834 + 20639121408z`. -/
def route14r138 : Chain :=
  ⟨⟨1304194834, 20639121408⟩, 20,
    [⟨⟨103163851, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨610651819, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨163024363, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨652097458, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨343491643, 5435817984⟩, false, 26, 26⟩], 20⟩

theorem row14r138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1304194834 20639121408 :=
  path (face J) hinv route14r138 (by decide +kernel)

/-- Row (2,14), `t = 170 + 2187z`: buyer `1606184722 + 20639121408z`. -/
def route14r170 : Chain :=
  ⟨⟨1606184722, 20639121408⟩, 20,
    [⟨⟨1504099819, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1606184722 20639121408 :=
  path (face J) hinv route14r170 (by decide +kernel)

/-- Row (2,14), `t = 261 + 2187z`: buyer `2464968466 + 20639121408z`. -/
def route14r261 : Chain :=
  ⟨⟨2464968466, 20639121408⟩, 20,
    [⟨⟨1731226132, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨60863419, 509607936⟩, false, 21, 21⟩,
     ⟨⟨2308301515, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2464968466 20639121408 :=
  path (face J) hinv route14r261 (by decide +kernel)

/-- Row (2,14), `t = 306 + 2187z`: buyer `2889641746 + 20639121408z`. -/
def route14r306 : Chain :=
  ⟨⟨2889641746, 20639121408⟩, 20,
    [⟨⟨285396715, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1352991835, 9663676416⟩, true, 30, 30⟩], 20⟩

theorem row14r306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2889641746 20639121408 :=
  path (face J) hinv route14r306 (by decide +kernel)

/-- Row (2,14), `t = 352 + 2187z`: buyer `3323752210 + 20639121408z`. -/
def route14r352 : Chain :=
  ⟨⟨3323752210, 20639121408⟩, 20,
    [⟨⟨3112503211, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3323752210 20639121408 :=
  path (face J) hinv route14r352 (by decide +kernel)

/-- Row (2,14), `t = 400 + 2187z`: buyer `3776737042 + 20639121408z`. -/
def route14r400 : Chain :=
  ⟨⟨3776737042, 20639121408⟩, 20,
    [⟨⟨3357099595, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2590354, 14155776⟩, true, 19, 19⟩,
     ⟨⟨1768348756, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3776737042 20639121408 :=
  path (face J) hinv route14r400 (by decide +kernel)

/-- Row (2,14), `t = 463 + 2187z`: buyer `4371279634 + 20639121408z`. -/
def route14r463 : Chain :=
  ⟨⟨4371279634, 20639121408⟩, 20,
    [⟨⟨3885581899, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1151283547, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨546409972, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨4093452532, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4371279634 20639121408 :=
  path (face J) hinv route14r463 (by decide +kernel)

/-- Row (2,14), `t = 487 + 2187z`: buyer `4597772050 + 20639121408z`. -/
def route14r487 : Chain :=
  ⟨⟨4597772050, 20639121408⟩, 20,
    [⟨⟨1076387419, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4305549682, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4597772050 20639121408 :=
  path (face J) hinv route14r487 (by decide +kernel)

/-- Row (2,14), `t = 507 + 2187z`: buyer `4786515730 + 20639121408z`. -/
def route14r507 : Chain :=
  ⟨⟨4786515730, 20639121408⟩, 20,
    [⟨⟨378620875, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨840430747, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2836453771, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨4482297307, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4786515730 20639121408 :=
  path (face J) hinv route14r507 (by decide +kernel)

/-- Row (2,14), `t = 518 + 2187z`: buyer `4890324754 + 20639121408z`. -/
def route14r518 : Chain :=
  ⟨⟨4890324754, 20639121408⟩, 20,
    [⟨⟨386832331, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨1144877131, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨858657844, 3623878656⟩, false, 27, 27⟩], 20⟩

theorem row14r518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4890324754 20639121408 :=
  path (face J) hinv route14r518 (by decide +kernel)

/-- Row (2,14), `t = 552 + 2187z`: buyer `5211189010 + 20639121408z`. -/
def route14r552 : Chain :=
  ⟨⟨5211189010, 20639121408⟩, 20,
    [⟨⟨4117482676, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1219994866, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5211189010 20639121408 :=
  path (face J) hinv route14r552 (by decide +kernel)

/-- Row (2,14), `t = 579 + 2187z`: buyer `5465992978 + 20639121408z`. -/
def route14r579 : Chain :=
  ⟨⟨5465992978, 20639121408⟩, 20,
    [⟨⟨1439603083, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1214665138, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨89975179, 339738624⟩, false, 22, 22⟩,
     ⟨⟨2559294379, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5465992978 20639121408 :=
  path (face J) hinv route14r579 (by decide +kernel)

/-- Row (2,14), `t = 662 + 2187z`: buyer `6249279250 + 20639121408z`. -/
def route14r662 : Chain :=
  ⟨⟨6249279250, 20639121408⟩, 20,
    [⟨⟨925819147, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1234425547, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨781159924, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨5852091403, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6249279250 20639121408 :=
  path (face J) hinv route14r662 (by decide +kernel)

/-- Row (2,14), `t = 670 + 2187z`: buyer `6324776722 + 20639121408z`. -/
def route14r670 : Chain :=
  ⟨⟨6324776722, 20639121408⟩, 20,
    [⟨⟨2961395227, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6324776722 20639121408 :=
  path (face J) hinv route14r670 (by decide +kernel)

/-- Row (2,14), `t = 675 + 2187z`: buyer `6371962642 + 20639121408z`. -/
def route14r675 : Chain :=
  ⟨⟨6371962642, 20639121408⟩, 20,
    [⟨⟨3775977874, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨796495339, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨3185981362, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨745872148, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1491744340, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6371962642 20639121408 :=
  path (face J) hinv route14r675 (by decide +kernel)

/-- Row (2,14), `t = 701 + 2187z`: buyer `6617329426 + 20639121408z`. -/
def route14r701 : Chain :=
  ⟨⟨6617329426, 20639121408⟩, 20,
    [⟨⟨523441099, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨3098374651, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨827166187, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨3308664754, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6462235, 20155392⟩, false, 10, 10⟩,
     ⟨⟨1549187083, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3485671444, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨774593659, 2415919104⟩, false, 28, 28⟩], 20⟩

theorem row14r701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6617329426 20639121408 :=
  path (face J) hinv route14r701 (by decide +kernel)

/-- Row (2,14), `t = 753 + 2187z`: buyer `7108062994 + 20639121408z`. -/
def route14r753 : Chain :=
  ⟨⟨7108062994, 20639121408⟩, 20,
    [⟨⟨6656293099, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7108062994 20639121408 :=
  path (face J) hinv route14r753 (by decide +kernel)

/-- Row (2,14), `t = 864 + 2187z`: buyer `8155590418 + 20639121408z`. -/
def route14r864 : Chain :=
  ⟨⟨8155590418, 20639121408⟩, 20,
    [⟨⟨645119947, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨604117810, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨7637242699, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1909310635, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7637242420, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8155590418 20639121408 :=
  path (face J) hinv route14r864 (by decide +kernel)

/-- Row (2,14), `t = 888 + 2187z`: buyer `8382082834 + 20639121408z`. -/
def route14r888 : Chain :=
  ⟨⟨8382082834, 20639121408⟩, 20,
    [⟨⟨1962334891, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2357460820, 5804752896⟩, false, 15, 15⟩,
     ⟨⟨931342546, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1047760372, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨7849339570, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8382082834 20639121408 :=
  path (face J) hinv route14r888 (by decide +kernel)

/-- Row (2,14), `t = 980 + 2187z`: buyer `9250303762 + 20639121408z`. -/
def route14r980 : Chain :=
  ⟨⟨9250303762, 20639121408⟩, 20,
    [⟨⟨4872587986, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨406048987, 905969664⟩, false, 25, 25⟩,
     ⟨⟨4331189323, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9250303762 20639121408 :=
  path (face J) hinv route14r980 (by decide +kernel)

/-- Row (2,14), `t = 1009 + 2187z`: buyer `9523982098 + 20639121408z`. -/
def route14r1009 : Chain :=
  ⟨⟨9523982098, 20639121408⟩, 20,
    [⟨⟨8918662699, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3344498452, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨8918662708, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r1009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9523982098 20639121408 :=
  path (face J) hinv route14r1009 (by decide +kernel)

/-- Row (2,14), `t = 1070 + 2187z`: buyer `10099650322 + 20639121408z`. -/
def route14r1070 : Chain :=
  ⟨⟨10099650322, 20639121408⟩, 20,
    [⟨⟨2364435739, 4831838208⟩, true, 29, 29⟩], 20⟩

theorem row14r1070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10099650322 20639121408 :=
  path (face J) hinv route14r1070 (by decide +kernel)

/-- Row (2,14), `t = 1071 + 2187z`: buyer `10109087506 + 20639121408z`. -/
def route14r1071 : Chain :=
  ⟨⟨10109087506, 20639121408⟩, 20,
    [⟨⟨1183322539, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2246463883, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨2662475707, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1996856596, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨4733290171, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r1071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10109087506 20639121408 :=
  path (face J) hinv route14r1071 (by decide +kernel)

/-- Row (2,14), `t = 1154 + 2187z`: buyer `10892373778 + 20639121408z`. -/
def route14r1154 : Chain :=
  ⟨⟨10892373778, 20639121408⟩, 20,
    [⟨⟨358596667, 679477248⟩, true, 23, 23⟩,
     ⟨⟨10200082987, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r1154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10892373778 20639121408 :=
  path (face J) hinv route14r1154 (by decide +kernel)

/-- Row (2,14), `t = 1202 + 2187z`: buyer `11345358610 + 20639121408z`. -/
def route14r1202 : Chain :=
  ⟨⟨11345358610, 20639121408⟩, 20,
    [⟨⟨373509748, 679477248⟩, true, 23, 23⟩,
     ⟨⟨5312138644, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r1202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11345358610 20639121408 :=
  path (face J) hinv route14r1202 (by decide +kernel)

/-- Row (2,14), `t = 1309 + 2187z`: buyer `12355137298 + 20639121408z`. -/
def route14r1309 : Chain :=
  ⟨⟨12355137298, 20639121408⟩, 20,
    [⟨⟨10982344267, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨11569877083, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r1309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12355137298 20639121408 :=
  path (face J) hinv route14r1309 (by decide +kernel)

/-- Row (2,14), `t = 1356 + 2187z`: buyer `12798684946 + 20639121408z`. -/
def route14r1356 : Chain :=
  ⟨⟨12798684946, 20639121408⟩, 20,
    [⟨⟨1012395979, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨948050740, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨8988925204, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨10112541355, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨11985234004, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r1356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12798684946 20639121408 :=
  path (face J) hinv route14r1356 (by decide +kernel)

/-- Row (2,14), `t = 1373 + 2187z`: buyer `12959117074 + 20639121408z`. -/
def route14r1373 : Chain :=
  ⟨⟨12959117074, 20639121408⟩, 20,
    [⟨⟨12135469483, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r1373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12959117074 20639121408 :=
  path (face J) hinv route14r1373 (by decide +kernel)

/-- Row (2,14), `t = 1472 + 2187z`: buyer `13893398290 + 20639121408z`. -/
def route14r1472 : Chain :=
  ⟨⟨13893398290, 20639121408⟩, 20,
    [⟨⟨6505185115, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r1472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13893398290 20639121408 :=
  path (face J) hinv route14r1472 (by decide +kernel)

/-- Row (2,14), `t = 1562 + 2187z`: buyer `14742744850 + 20639121408z`. -/
def route14r1562 : Chain :=
  ⟨⟨14742744850, 20639121408⟩, 20,
    [⟨⟨5177150452, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1725716818, 2415919104⟩, false, 28, 28⟩], 20⟩

theorem row14r1562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14742744850 20639121408 :=
  path (face J) hinv route14r1562 (by decide +kernel)

/-- Row (2,14), `t = 1616 + 2187z`: buyer `15252352786 + 20639121408z`. -/
def route14r1616 : Chain :=
  ⟨⟨15252352786, 20639121408⟩, 20,
    [⟨⟨3012810427, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3570738283, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r1616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15252352786 20639121408 :=
  path (face J) hinv route14r1616 (by decide +kernel)

/-- Row (2,14), `t = 1646 + 2187z`: buyer `15535468306 + 20639121408z`. -/
def route14r1646 : Chain :=
  ⟨⟨15535468306, 20639121408⟩, 20,
    [⟨⟨7373278900, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨10911055924, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨14548074571, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r1646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15535468306 20639121408 :=
  path (face J) hinv route14r1646 (by decide +kernel)

/-- Row (2,14), `t = 1691 + 2187z`: buyer `15960141586 + 20639121408z`. -/
def route14r1691 : Chain :=
  ⟨⟨15960141586, 20639121408⟩, 20,
    [⟨⟨7472878363, 9663676416⟩, true, 30, 30⟩], 20⟩

theorem row14r1691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15960141586 20639121408 :=
  path (face J) hinv route14r1691 (by decide +kernel)

/-- Row (2,14), `t = 1710 + 2187z`: buyer `16139448082 + 20639121408z`. -/
def route14r1710 : Chain :=
  ⟨⟨16139448082, 20639121408⟩, 20,
    [⟨⟨15113666971, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r1710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16139448082 20639121408 :=
  path (face J) hinv route14r1710 (by decide +kernel)

/-- Row (2,14), `t = 1808 + 2187z`: buyer `17064292114 + 20639121408z`. -/
def route14r1808 : Chain :=
  ⟨⟨17064292114, 20639121408⟩, 20,
    [⟨⟨8988598315, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7989865291, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1997466292, 2415919104⟩, false, 28, 28⟩], 20⟩

theorem row14r1808_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17064292114 20639121408 :=
  path (face J) hinv route14r1808 (by decide +kernel)

/-- Row (2,14), `t = 1833 + 2187z`: buyer `17300221714 + 20639121408z`. -/
def route14r1833 : Chain :=
  ⟨⟨17300221714, 20639121408⟩, 20,
    [⟨⟨1368474571, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨8100332443, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4556437003, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨8100332434, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r1833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17300221714 20639121408 :=
  path (face J) hinv route14r1833 (by decide +kernel)

/-- Row (2,14), `t = 1892 + 2187z`: buyer `17857015570 + 20639121408z`. -/
def route14r1892 : Chain :=
  ⟨⟨17857015570, 20639121408⟩, 20,
    [⟨⟨16722070363, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r1892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17857015570 20639121408 :=
  path (face J) hinv route14r1892 (by decide +kernel)

/-- Row (2,14), `t = 1964 + 2187z`: buyer `18536492818 + 20639121408z`. -/
def route14r1964 : Chain :=
  ⟨⟨18536492818, 20639121408⟩, 20,
    [⟨⟨7323058891, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8679180907, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r1964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18536492818 20639121408 :=
  path (face J) hinv route14r1964 (by decide +kernel)

/-- Row (2,14), `t = 1967 + 2187z`: buyer `18564804370 + 20639121408z`. -/
def route14r1967 : Chain :=
  ⟨⟨18564804370, 20639121408⟩, 20,
    [⟨⟨1468505035, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨17384873995, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨515689012, 573308928⟩, true, 18, 18⟩,
     ⟨⟨6519327508, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨18129691, 20155392⟩, true, 10, 10⟩,
     ⟨⟨3259663867, 3623878656⟩, false, 27, 27⟩], 20⟩

theorem row14r1967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18564804370 20639121408 :=
  path (face J) hinv route14r1967 (by decide +kernel)

/-- Row (2,14), `t = 1976 + 2187z`: buyer `18649739026 + 20639121408z`. -/
def route14r1976 : Chain :=
  ⟨⟨18649739026, 20639121408⟩, 20,
    [⟨⟨15735717298, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨17464410379, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨57560923, 63700992⟩, true, 18, 18⟩,
     ⟨⟨3274576948, 3623878656⟩, false, 27, 27⟩], 20⟩

theorem row14r1976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18649739026 20639121408 :=
  path (face J) hinv route14r1976 (by decide +kernel)

/-- Row (2,14), `t = 2060 + 2187z`: buyer `19442462482 + 20639121408z`. -/
def route14r2060 : Chain :=
  ⟨⟨19442462482, 20639121408⟩, 20,
    [⟨⟨16404577714, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨2560324276, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4551687604, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r2060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19442462482 20639121408 :=
  path (face J) hinv route14r2060 (by decide +kernel)

/-- Row (2,14), `t = 2111 + 2187z`: buyer `19923758866 + 20639121408z`. -/
def route14r2111 : Chain :=
  ⟨⟨19923758866, 20639121408⟩, 20,
    [⟨⟨1576000459, 1632586752⟩, true, 10, 10⟩,
     ⟨⟨13993092667, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2490469867, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨9961879474, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨18657456859, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r2111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19923758866 20639121408 :=
  path (face J) hinv route14r2111 (by decide +kernel)

/-- Row (2,14), `t = 2186 + 2187z`: buyer `20631547666 + 20639121408z`. -/
def route14r2186 : Chain :=
  ⟨⟨20631547666, 20639121408⟩, 20,
    [⟨⟨5433823252, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨9660130228, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r2186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20631547666 20639121408 :=
  path (face J) hinv route14r2186 (by decide +kernel)

end CollatzConjecture.UnifiedTernary2187Row14
