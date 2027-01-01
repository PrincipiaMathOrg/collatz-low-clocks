import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,11): 112 new classes

Formalizes the 112 new exact face-price Bottom-helper paths of
n-96f85e4912 on row (2,11) (t list in note.md, mod 6561), each
at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 112 whole ternary progressions only (each 1/6561
of the row parameter, not lifts of the 322 mod-2187 classes,
whose 966 lifts are excluded; parents t=260, 377, 1133, 1638,
1781 mod 2187 have all three lifts paid by separate
certificates, no mod-2187 certificate): no whole row is closed,
neither callback is discharged, and Collatz itself remains open.
Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Binary overlap not computed, no net coverage
claimed. -/

namespace CollatzConjecture.UnifiedTernary6561Row11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,11), `t = 106 + 6561z`: buyer `125136658 + 7739670528z`. -/
def route11r106 : Chain :=
  ⟨⟨125136658, 7739670528⟩, 17,
    [⟨⟨32957803, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨39061099, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125136658 7739670528 :=
  path (face J) hinv route11r106 (by decide +kernel)

/-- Row (2,11), `t = 232 + 6561z`: buyer `273772306 + 7739670528z`. -/
def route11r232 : Chain :=
  ⟨⟨273772306, 7739670528⟩, 17,
    [⟨⟨16023250, 452984832⟩, true, 24, 24⟩,
     ⟨⟨16023259, 452984832⟩, false, 24, 24⟩,
     ⟨⟨2253259, 63700992⟩, true, 18, 18⟩,
     ⟨⟨170914699, 4831838208⟩, true, 29, 29⟩], 17⟩

theorem row11r232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273772306 7739670528 :=
  path (face J) hinv route11r232 (by decide +kernel)

/-- Row (2,11), `t = 260 + 6561z`: buyer `306802450 + 7739670528z`. -/
def route11r260 : Chain :=
  ⟨⟨306802450, 7739670528⟩, 17,
    [⟨⟨25566868, 644972544⟩, true, 15, 15⟩,
     ⟨⟨47883835, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨272713492, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1893835, 47775744⟩, true, 16, 16⟩,
     ⟨⟨68178322, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306802450 7739670528 :=
  path (face J) hinv route11r260 (by decide +kernel)

/-- Row (2,11), `t = 296 + 6561z`: buyer `349269778 + 7739670528z`. -/
def route11r296 : Chain :=
  ⟨⟨349269778, 7739670528⟩, 17,
    [⟨⟨29105812, 644972544⟩, true, 15, 15⟩,
     ⟨⟨218047474, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨54511858, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨61325812, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨77615506, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349269778 7739670528 :=
  path (face J) hinv route11r296 (by decide +kernel)

/-- Row (2,11), `t = 316 + 6561z`: buyer `372862738 + 7739670528z`. -/
def route11r316 : Chain :=
  ⟨⟨372862738, 7739670528⟩, 17,
    [⟨⟨220955698, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1534411, 31850496⟩, true, 17, 17⟩,
     ⟨⟨55238932, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨232776370, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 372862738 7739670528 :=
  path (face J) hinv route11r316 (by decide +kernel)

/-- Row (2,11), `t = 377 + 6561z`: buyer `444821266 + 7739670528z`. -/
def route11r377 : Chain :=
  ⟨⟨444821266, 7739670528⟩, 17,
    [⟨⟨37068436, 644972544⟩, true, 15, 15⟩,
     ⟨⟨74136907, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨416549746, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1627147, 28311552⟩, true, 20, 20⟩,
     ⟨⟨34712434, 603979776⟩, false, 26, 26⟩,
     ⟨⟨138849778, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨98849170, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 444821266 7739670528 :=
  path (face J) hinv route11r377 (by decide +kernel)

/-- Row (2,11), `t = 392 + 6561z`: buyer `462515986 + 7739670528z`. -/
def route11r392 : Chain :=
  ⟨⟨462515986, 7739670528⟩, 17,
    [⟨⟨162419860, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨11420146, 191102976⟩, false, 18, 18⟩,
     ⟨⟨162419851, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨20302507, 339738624⟩, false, 22, 22⟩,
     ⟨⟨288746452, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 462515986 7739670528 :=
  path (face J) hinv route11r392 (by decide +kernel)

/-- Row (2,11), `t = 445 + 6561z`: buyer `525037330 + 7739670528z`. -/
def route11r445 : Chain :=
  ⟨⟨525037330, 7739670528⟩, 17,
    [⟨⟨207422155, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨327778219, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 525037330 7739670528 :=
  path (face J) hinv route11r445 (by decide +kernel)

/-- Row (2,11), `t = 458 + 6561z`: buyer `540372754 + 7739670528z`. -/
def route11r458 : Chain :=
  ⟨⟨540372754, 7739670528⟩, 17,
    [⟨⟨45031060, 644972544⟩, true, 15, 15⟩,
     ⟨⟨15010354, 214990848⟩, false, 15, 15⟩,
     ⟨⟨84338011, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨120082834, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 540372754 7739670528 :=
  path (face J) hinv route11r458 (by decide +kernel)

/-- Row (2,11), `t = 539 + 6561z`: buyer `635924242 + 7739670528z`. -/
def route11r539 : Chain :=
  ⟨⟨635924242, 7739670528⟩, 17,
    [⟨⟨52993684, 644972544⟩, true, 15, 15⟩,
     ⟨⟨198502228, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨223315156, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨74438164, 905969664⟩, true, 25, 25⟩,
     ⟨⟨141316498, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 635924242 7739670528 :=
  path (face J) hinv route11r539 (by decide +kernel)

/-- Row (2,11), `t = 584 + 6561z`: buyer `689008402 + 7739670528z`. -/
def route11r584 : Chain :=
  ⟨⟨689008402, 7739670528⟩, 17,
    [⟨⟨57417364, 644972544⟩, true, 15, 15⟩,
     ⟨⟨241956370, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨430144651, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨161304274, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨153112978, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 689008402 7739670528 :=
  path (face J) hinv route11r584 (by decide +kernel)

/-- Row (2,11), `t = 685 + 6561z`: buyer `808152850 + 7739670528z`. -/
def route11r685 : Chain :=
  ⟨⟨808152850, 7739670528⟩, 17,
    [⟨⟨681878962, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨504525835, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨106423435, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨31532914, 301989888⟩, false, 25, 25⟩,
     ⟨⟨504525844, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 808152850 7739670528 :=
  path (face J) hinv route11r685 (by decide +kernel)

/-- Row (2,11), `t = 849 + 6561z`: buyer `1001615122 + 7739670528z`. -/
def route11r849 : Chain :=
  ⟨⟨1001615122, 7739670528⟩, 17,
    [⟨⟨175866571, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨351733204, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨289819, 2239488⟩, false, 10, 10⟩,
     ⟨⟨197849899, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨625303387, 4831838208⟩, true, 29, 29⟩], 17⟩

theorem row11r849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1001615122 7739670528 :=
  path (face J) hinv route11r849 (by decide +kernel)

/-- Row (2,11), `t = 1032 + 6561z`: buyer `1217490706 + 7739670528z`. -/
def route11r1032 : Chain :=
  ⟨⟨1217490706, 7739670528⟩, 17,
    [⟨⟨760073428, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨190018324, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨480983986, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨320655988, 2038431744⟩, false, 23, 23⟩], 17⟩

theorem row11r1032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1217490706 7739670528 :=
  path (face J) hinv route11r1032 (by decide +kernel)

/-- Row (2,11), `t = 1133 + 6561z`: buyer `1336635154 + 7739670528z`. -/
def route11r1133 : Chain :=
  ⟨⟨1336635154, 7739670528⟩, 17,
    [⟨⟨111386260, 644972544⟩, true, 15, 15⟩,
     ⟨⟨234690418, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1188120340, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨33003307, 191102976⟩, false, 18, 18⟩,
     ⟨⟨417226996, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨297030034, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r1133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1336635154 7739670528 :=
  path (face J) hinv route11r1133 (by decide +kernel)

/-- Row (2,11), `t = 1258 + 6561z`: buyer `1484091154 + 7739670528z`. -/
def route11r1258 : Chain :=
  ⟨⟨1484091154, 7739670528⟩, 17,
    [⟨⟨231627691, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨43430194, 226492416⟩, true, 23, 23⟩,
     ⟨⟨231627700, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r1258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1484091154 7739670528 :=
  path (face J) hinv route11r1258 (by decide +kernel)

/-- Row (2,11), `t = 1268 + 6561z`: buyer `1495887634 + 7739670528z`. -/
def route11r1268 : Chain :=
  ⟨⟨1495887634, 7739670528⟩, 17,
    [⟨⟨124657300, 644972544⟩, true, 15, 15⟩,
     ⟨⟨116734420, 603979776⟩, true, 26, 26⟩,
     ⟨⟨525305044, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨58367179, 301989888⟩, true, 25, 25⟩,
     ⟨⟨590967883, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨332419474, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r1268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1495887634 7739670528 :=
  path (face J) hinv route11r1268 (by decide +kernel)

/-- Row (2,11), `t = 1284 + 6561z`: buyer `1514762002 + 7739670528z`. -/
def route11r1284 : Chain :=
  ⟨⟨1514762002, 7739670528⟩, 17,
    [⟨⟨945658459, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r1284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1514762002 7739670528 :=
  path (face J) hinv route11r1284 (by decide +kernel)

/-- Row (2,11), `t = 1408 + 6561z`: buyer `1661038354 + 7739670528z`. -/
def route11r1408 : Chain :=
  ⟨⟨1661038354, 7739670528⟩, 17,
    [⟨⟨1555467058, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1036978066, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r1408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1661038354 7739670528 :=
  path (face J) hinv route11r1408 (by decide +kernel)

/-- Row (2,11), `t = 1413 + 6561z`: buyer `1666936594 + 7739670528z`. -/
def route11r1413 : Chain :=
  ⟨⟨1666936594, 7739670528⟩, 17,
    [⟨⟨1406477746, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨1040660299, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1040660308, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r1413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1666936594 7739670528 :=
  path (face J) hinv route11r1413 (by decide +kernel)

/-- Row (2,11), `t = 1420 + 6561z`: buyer `1675194130 + 7739670528z`. -/
def route11r1420 : Chain :=
  ⟨⟨1675194130, 7739670528⟩, 17,
    [⟨⟨1568723122, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6893803, 31850496⟩, true, 17, 17⟩,
     ⟨⟨522907723, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1675194130 7739670528 :=
  path (face J) hinv route11r1420 (by decide +kernel)

/-- Row (2,11), `t = 1475 + 6561z`: buyer `1740074770 + 7739670528z`. -/
def route11r1475 : Chain :=
  ⟨⟨1740074770, 7739670528⟩, 17,
    [⟨⟨145006228, 644972544⟩, true, 15, 15⟩,
     ⟨⟨271580050, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨8486875, 37748736⟩, false, 22, 22⟩,
     ⟨⟨10741195, 47775744⟩, true, 16, 16⟩,
     ⟨⟨386683282, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r1475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1740074770 7739670528 :=
  path (face J) hinv route11r1475 (by decide +kernel)

/-- Row (2,11), `t = 1491 + 6561z`: buyer `1758949138 + 7739670528z`. -/
def route11r1491 : Chain :=
  ⟨⟨1758949138, 7739670528⟩, 17,
    [⟨⟨1647154891, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨231631156, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨8143282, 35831808⟩, false, 14, 14⟩,
     ⟨⟨549051643, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1758949138 7739670528 :=
  path (face J) hinv route11r1491 (by decide +kernel)

/-- Row (2,11), `t = 1553 + 6561z`: buyer `1832087314 + 7739670528z`. -/
def route11r1553 : Chain :=
  ⟨⟨1832087314, 7739670528⟩, 17,
    [⟨⟨1545823666, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨428911156, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨571881547, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨643366738, 2717908992⟩, false, 25, 25⟩], 17⟩

theorem row11r1553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1832087314 7739670528 :=
  path (face J) hinv route11r1553 (by decide +kernel)

/-- Row (2,11), `t = 1577 + 6561z`: buyer `1860398866 + 7739670528z`. -/
def route11r1577 : Chain :=
  ⟨⟨1860398866, 7739670528⟩, 17,
    [⟨⟨1653687883, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1161437851, 4831838208⟩, true, 29, 29⟩], 17⟩

theorem row11r1577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1860398866 7739670528 :=
  path (face J) hinv route11r1577 (by decide +kernel)

/-- Row (2,11), `t = 1638 + 6561z`: buyer `1932357394 + 7739670528z`. -/
def route11r1638 : Chain :=
  ⟨⟨1932357394, 7739670528⟩, 17,
    [⟨⟨254466811, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨56548180, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1809545428, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨18849394, 75497472⟩, false, 23, 23⟩,
     ⟨⟨1809541810, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r1638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1932357394 7739670528 :=
  path (face J) hinv route11r1638 (by decide +kernel)

/-- Row (2,11), `t = 1664 + 6561z`: buyer `1963028242 + 7739670528z`. -/
def route11r1664 : Chain :=
  ⟨⟨1963028242, 7739670528⟩, 17,
    [⟨⟨163585684, 644972544⟩, true, 15, 15⟩,
     ⟨⟨306377236, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨9574219, 37748736⟩, false, 22, 22⟩,
     ⟨⟨4544020, 17915904⟩, true, 13, 13⟩,
     ⟨⟨612754354, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨436228498, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r1664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1963028242 7739670528 :=
  path (face J) hinv route11r1664 (by decide +kernel)

/-- Row (2,11), `t = 1754 + 6561z`: buyer `2069196562 + 7739670528z`. -/
def route11r1754 : Chain :=
  ⟨⟨2069196562, 7739670528⟩, 17,
    [⟨⟨172433044, 644972544⟩, true, 15, 15⟩,
     ⟨⟨322947307, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨459821458, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r1754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2069196562 7739670528 :=
  path (face J) hinv route11r1754 (by decide +kernel)

/-- Row (2,11), `t = 1781 + 6561z`: buyer `2101047058 + 7739670528z`. -/
def route11r1781 : Chain :=
  ⟨⟨2101047058, 7739670528⟩, 17,
    [⟨⟨1311673330, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨466899346, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r1781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2101047058 7739670528 :=
  path (face J) hinv route11r1781 (by decide +kernel)

/-- Row (2,11), `t = 1843 + 6561z`: buyer `2174185234 + 7739670528z`. -/
def route11r1843 : Chain :=
  ⟨⟨2174185234, 7739670528⟩, 17,
    [⟨⟨763499890, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨169666642, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r1843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2174185234 7739670528 :=
  path (face J) hinv route11r1843 (by decide +kernel)

/-- Row (2,11), `t = 1884 + 6561z`: buyer `2222550802 + 7739670528z`. -/
def route11r1884 : Chain :=
  ⟨⟨2222550802, 7739670528⟩, 17,
    [⟨⟨1387527499, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨109755595, 382205952⟩, false, 19, 19⟩,
     ⟨⟨48780235, 169869312⟩, false, 21, 21⟩,
     ⟨⟨2081291284, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r1884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2222550802 7739670528 :=
  path (face J) hinv route11r1884 (by decide +kernel)

/-- Row (2,11), `t = 2012 + 6561z`: buyer `2373545746 + 7739670528z`. -/
def route11r2012 : Chain :=
  ⟨⟨2373545746, 7739670528⟩, 17,
    [⟨⟨1481792923, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r2012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2373545746 7739670528 :=
  path (face J) hinv route11r2012 (by decide +kernel)

/-- Row (2,11), `t = 2065 + 6561z`: buyer `2436067090 + 7739670528z`. -/
def route11r2065 : Chain :=
  ⟨⟨2436067090, 7739670528⟩, 17,
    [⟨⟨2055431602, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨721797652, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1520824690, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r2065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2436067090 7739670528 :=
  path (face J) hinv route11r2065 (by decide +kernel)

/-- Row (2,11), `t = 2148 + 6561z`: buyer `2533977874 + 7739670528z`. -/
def route11r2148 : Chain :=
  ⟨⟨2533977874, 7739670528⟩, 17,
    [⟨⟨1334770219, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨41711572, 127401984⟩, true, 19, 19⟩,
     ⟨⟨31283668, 95551488⟩, false, 17, 17⟩,
     ⟨⟨2474587, 7558272⟩, true, 7, 7⟩,
     ⟨⟨790974955, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r2148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2533977874 7739670528 :=
  path (face J) hinv route11r2148 (by decide +kernel)

/-- Row (2,11), `t = 2305 + 6561z`: buyer `2719182610 + 7739670528z`. -/
def route11r2305 : Chain :=
  ⟨⟨2719182610, 7739670528⟩, 17,
    [⟨⟨1432326619, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨318294802, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1697572315, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r2305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2719182610 7739670528 :=
  path (face J) hinv route11r2305 (by decide +kernel)

/-- Row (2,11), `t = 2325 + 6561z`: buyer `2742775570 + 7739670528z`. -/
def route11r2325 : Chain :=
  ⟨⟨2742775570, 7739670528⟩, 17,
    [⟨⟨2314216882, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨2568451915, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨214037650, 603979776⟩, false, 26, 26⟩,
     ⟨⟨214037659, 603979776⟩, false, 26, 26⟩,
     ⟨⟨722377099, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨856150642, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r2325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2742775570 7739670528 :=
  path (face J) hinv route11r2325 (by decide +kernel)

/-- Row (2,11), `t = 2428 + 6561z`: buyer `2864279314 + 7739670528z`. -/
def route11r2428 : Chain :=
  ⟨⟨2864279314, 7739670528⟩, 17,
    [⟨⟨1341116587, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨894077803, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨447038866, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨2011674907, 5435817984⟩, true, 26, 26⟩], 17⟩

theorem row11r2428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2864279314 7739670528 :=
  path (face J) hinv route11r2428 (by decide +kernel)

/-- Row (2,11), `t = 2447 + 6561z`: buyer `2886692626 + 7739670528z`. -/
def route11r2447 : Chain :=
  ⟨⟨2886692626, 7739670528⟩, 17,
    [⟨⟨1802147995, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨641487250, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r2447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2886692626 7739670528 :=
  path (face J) hinv route11r2447 (by decide +kernel)

/-- Row (2,11), `t = 2483 + 6561z`: buyer `2929159954 + 7739670528z`. -/
def route11r2483 : Chain :=
  ⟨⟨2929159954, 7739670528⟩, 17,
    [⟨⟨228582514, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1828660114, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨514310644, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨650924434, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r2483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2929159954 7739670528 :=
  path (face J) hinv route11r2483 (by decide +kernel)

/-- Row (2,11), `t = 2539 + 6561z`: buyer `2995220242 + 7739670528z`. -/
def route11r2539 : Chain :=
  ⟨⟨2995220242, 7739670528⟩, 17,
    [⟨⟨1051819435, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨934950610, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨197216146, 509607936⟩, false, 21, 21⟩,
     ⟨⟨887472658, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1577729179, 4076863488⟩, true, 24, 24⟩], 17⟩

theorem row11r2539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2995220242 7739670528 :=
  path (face J) hinv route11r2539 (by decide +kernel)

/-- Row (2,11), `t = 2564 + 6561z`: buyer `3024711442 + 7739670528z`. -/
def route11r2564 : Chain :=
  ⟨⟨3024711442, 7739670528⟩, 17,
    [⟨⟨252059284, 644972544⟩, true, 15, 15⟩,
     ⟨⟨944156251, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1512355762, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨672158098, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r2564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3024711442 7739670528 :=
  path (face J) hinv route11r2564 (by decide +kernel)

/-- Row (2,11), `t = 2637 + 6561z`: buyer `3110825746 + 7739670528z`. -/
def route11r2637 : Chain :=
  ⟨⟨3110825746, 7739670528⟩, 17,
    [⟨⟨971036587, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2457936370, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨546208075, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1456554898, 3623878656⟩, false, 27, 27⟩], 17⟩

theorem row11r2637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3110825746 7739670528 :=
  path (face J) hinv route11r2637 (by decide +kernel)

/-- Row (2,11), `t = 2770 + 6561z`: buyer `3267718930 + 7739670528z`. -/
def route11r2770 : Chain :=
  ⟨⟨3267718930, 7739670528⟩, 17,
    [⟨⟨2581901371, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨573755860, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1290950740, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨1147511755, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1020010420, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r2770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3267718930 7739670528 :=
  path (face J) hinv route11r2770 (by decide +kernel)

/-- Row (2,11), `t = 2771 + 6561z`: buyer `3268898578 + 7739670528z`. -/
def route11r2771 : Chain :=
  ⟨⟨3268898578, 7739670528⟩, 17,
    [⟨⟨272408212, 644972544⟩, true, 15, 15⟩,
     ⟨⟨2040757291, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨726421906, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r2771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3268898578 7739670528 :=
  path (face J) hinv route11r2771 (by decide +kernel)

/-- Row (2,11), `t = 2845 + 6561z`: buyer `3356192530 + 7739670528z`. -/
def route11r2845 : Chain :=
  ⟨⟨3356192530, 7739670528⟩, 17,
    [⟨⟨662951611, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1767870964, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨523813618, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r2845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3356192530 7739670528 :=
  path (face J) hinv route11r2845 (by decide +kernel)

/-- Row (2,11), `t = 2851 + 6561z`: buyer `3363270418 + 7739670528z`. -/
def route11r2851 : Chain :=
  ⟨⟨3363270418, 7739670528⟩, 17,
    [⟨⟨1049836564, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2099673163, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r2851_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3363270418 7739670528 :=
  path (face J) hinv route11r2851 (by decide +kernel)

/-- Row (2,11), `t = 2976 + 6561z`: buyer `3510726418 + 7739670528z`. -/
def route11r2976 : Chain :=
  ⟨⟨3510726418, 7739670528⟩, 17,
    [⟨⟨2191729195, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨308211931, 679477248⟩, true, 23, 23⟩,
     ⟨⟨924635764, 2038431744⟩, false, 23, 23⟩], 17⟩

theorem row11r2976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3510726418 7739670528 :=
  path (face J) hinv route11r2976 (by decide +kernel)

/-- Row (2,11), `t = 3033 + 6561z`: buyer `3577966354 + 7739670528z`. -/
def route11r3033 : Chain :=
  ⟨⟨3577966354, 7739670528⟩, 17,
    [⟨⟨2233706779, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r3033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3577966354 7739670528 :=
  path (face J) hinv route11r3033 (by decide +kernel)

/-- Row (2,11), `t = 3053 + 6561z`: buyer `3601559314 + 7739670528z`. -/
def route11r3053 : Chain :=
  ⟨⟨3601559314, 7739670528⟩, 17,
    [⟨⟨1600693012, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1124217874, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r3053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3601559314 7739670528 :=
  path (face J) hinv route11r3053 (by decide +kernel)

/-- Row (2,11), `t = 3063 + 6561z`: buyer `3613355794 + 7739670528z`. -/
def route11r3063 : Chain :=
  ⟨⟨3613355794, 7739670528⟩, 17,
    [⟨⟨3048768946, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨1268887627, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨89218738, 191102976⟩, true, 18, 18⟩,
     ⟨⟨1127900116, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r3063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3613355794 7739670528 :=
  path (face J) hinv route11r3063 (by decide +kernel)

/-- Row (2,11), `t = 3131 + 6561z`: buyer `3693571858 + 7739670528z`. -/
def route11r3131 : Chain :=
  ⟨⟨3693571858, 7739670528⟩, 17,
    [⟨⟨576469675, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2305878706, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨173136178, 362797056⟩, false, 11, 11⟩,
     ⟨⟨324264187, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2918377684, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨20266507, 42467328⟩, false, 19, 19⟩,
     ⟨⟨820793746, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r3131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3693571858 7739670528 :=
  path (face J) hinv route11r3131 (by decide +kernel)

/-- Row (2,11), `t = 3166 + 6561z`: buyer `3734859538 + 7739670528z`. -/
def route11r3166 : Chain :=
  ⟨⟨3734859538, 7739670528⟩, 17,
    [⟨⟨2331654418, 4831838208⟩, true, 29, 29⟩], 17⟩

theorem row11r3166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3734859538 7739670528 :=
  path (face J) hinv route11r3166 (by decide +kernel)

/-- Row (2,11), `t = 3169 + 6561z`: buyer `3738398482 + 7739670528z`. -/
def route11r3169 : Chain :=
  ⟨⟨3738398482, 7739670528⟩, 17,
    [⟨⟨738449083, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1166931883, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r3169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3738398482 7739670528 :=
  path (face J) hinv route11r3169 (by decide +kernel)

/-- Row (2,11), `t = 3183 + 6561z`: buyer `3754913554 + 7739670528z`. -/
def route11r3183 : Chain :=
  ⟨⟨3754913554, 7739670528⟩, 17,
    [⟨⟨146510875, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1758130507, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨92713915, 191102976⟩, false, 18, 18⟩,
     ⟨⟨3516261067, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r3183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3754913554 7739670528 :=
  path (face J) hinv route11r3183 (by decide +kernel)

/-- Row (2,11), `t = 3203 + 6561z`: buyer `3778506514 + 7739670528z`. -/
def route11r3203 : Chain :=
  ⟨⟨3778506514, 7739670528⟩, 17,
    [⟨⟨589725748, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨589725460, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨186592852, 382205952⟩, false, 19, 19⟩,
     ⟨⟨18428923, 37748736⟩, true, 22, 22⟩,
     ⟨⟨839668114, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r3203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3778506514 7739670528 :=
  path (face J) hinv route11r3203 (by decide +kernel)

/-- Row (2,11), `t = 3212 + 6561z`: buyer `3789123346 + 7739670528z`. -/
def route11r3212 : Chain :=
  ⟨⟨3789123346, 7739670528⟩, 17,
    [⟨⟨315760276, 644972544⟩, true, 15, 15⟩,
     ⟨⟨631520587, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨2365531156, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨147845620, 301989888⟩, true, 25, 25⟩,
     ⟨⟨443536939, 905969664⟩, true, 25, 25⟩,
     ⟨⟨842027410, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r3212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3789123346 7739670528 :=
  path (face J) hinv route11r3212 (by decide +kernel)

/-- Row (2,11), `t = 3215 + 6561z`: buyer `3792662290 + 7739670528z`. -/
def route11r3215 : Chain :=
  ⟨⟨3792662290, 7739670528⟩, 17,
    [⟨⟨2367740395, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r3215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3792662290 7739670528 :=
  path (face J) hinv route11r3215 (by decide +kernel)

/-- Row (2,11), `t = 3320 + 6561z`: buyer `3916525330 + 7739670528z`. -/
def route11r3320 : Chain :=
  ⟨⟨3916525330, 7739670528⟩, 17,
    [⟨⟨1222533739, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨870338962, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r3320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3916525330 7739670528 :=
  path (face J) hinv route11r3320 (by decide +kernel)

/-- Row (2,11), `t = 3331 + 6561z`: buyer `3929501458 + 7739670528z`. -/
def route11r3331 : Chain :=
  ⟨⟨3929501458, 7739670528⟩, 17,
    [⟨⟨3315516850, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨459969076, 905969664⟩, true, 25, 25⟩,
     ⟨⟨2453168404, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3679752619, 7247757312⟩, true, 28, 28⟩], 17⟩

theorem row11r3331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3929501458 7739670528 :=
  path (face J) hinv route11r3331 (by decide +kernel)

/-- Row (2,11), `t = 3346 + 6561z`: buyer `3947196178 + 7739670528z`. -/
def route11r3346 : Chain :=
  ⟨⟨3947196178, 7739670528⟩, 17,
    [⟨⟨3330446770, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨3696322699, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨389846539, 764411904⟩, false, 20, 20⟩,
     ⟨⟨1232107570, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r3346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3947196178 7739670528 :=
  path (face J) hinv route11r3346 (by decide +kernel)

/-- Row (2,11), `t = 3450 + 6561z`: buyer `4069879570 + 7739670528z`. -/
def route11r3450 : Chain :=
  ⟨⟨4069879570, 7739670528⟩, 17,
    [⟨⟨401963410, 764411904⟩, true, 20, 20⟩,
     ⟨⟨2540805778, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r3450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4069879570 7739670528 :=
  path (face J) hinv route11r3450 (by decide +kernel)

/-- Row (2,11), `t = 3508 + 6561z`: buyer `4138299154 + 7739670528z`. -/
def route11r3508 : Chain :=
  ⟨⟨4138299154, 7739670528⟩, 17,
    [⟨⟨1089922411, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨60551227, 113246208⟩, false, 22, 22⟩,
     ⟨⟨2906458930, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2583519787, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r3508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4138299154 7739670528 :=
  path (face J) hinv route11r3508 (by decide +kernel)

/-- Row (2,11), `t = 3606 + 6561z`: buyer `4253904658 + 7739670528z`. -/
def route11r3606 : Chain :=
  ⟨⟨4253904658, 7739670528⟩, 17,
    [⟨⟨2240739883, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨78776011, 143327232⟩, false, 16, 16⟩,
     ⟨⟨1327845844, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2987653204, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨3361109851, 6115295232⟩, true, 23, 23⟩], 17⟩

theorem row11r3606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4253904658 7739670528 :=
  path (face J) hinv route11r3606 (by decide +kernel)

/-- Row (2,11), `t = 3791 + 6561z`: buyer `4472139538 + 7739670528z`. -/
def route11r3791 : Chain :=
  ⟨⟨4472139538, 7739670528⟩, 17,
    [⟨⟨3975235147, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3354104971, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨235835506, 408146688⟩, true, 8, 8⟩,
     ⟨⟨220846420, 382205952⟩, true, 19, 19⟩,
     ⟨⟨1395967348, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r3791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4472139538 7739670528 :=
  path (face J) hinv route11r3791 (by decide +kernel)

/-- Row (2,11), `t = 3825 + 6561z`: buyer `4512247570 + 7739670528z`. -/
def route11r3825 : Chain :=
  ⟨⟨4512247570, 7739670528⟩, 17,
    [⟨⟨594205435, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨132045652, 226492416⟩, true, 23, 23⟩,
     ⟨⟨704243476, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨4225460914, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r3825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4512247570 7739670528 :=
  path (face J) hinv route11r3825 (by decide +kernel)

/-- Row (2,11), `t = 3860 + 6561z`: buyer `4553535250 + 7739670528z`. -/
def route11r3860 : Chain :=
  ⟨⟨4553535250, 7739670528⟩, 17,
    [⟨⟨379461268, 644972544⟩, true, 15, 15⟩,
     ⟨⟨758922571, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨2842749748, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨355343563, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2132061652, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1011896722, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r3860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4553535250 7739670528 :=
  path (face J) hinv route11r3860 (by decide +kernel)

/-- Row (2,11), `t = 3941 + 6561z`: buyer `4649086738 + 7739670528z`. -/
def route11r3941 : Chain :=
  ⟨⟨4649086738, 7739670528⟩, 17,
    [⟨⟨3922666930, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨1451200978, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1033130386, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r3941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4649086738 7739670528 :=
  path (face J) hinv route11r3941 (by decide +kernel)

/-- Row (2,11), `t = 3968 + 6561z`: buyer `4680937234 + 7739670528z`. -/
def route11r3968 : Chain :=
  ⟨⟨4680937234, 7739670528⟩, 17,
    [⟨⟨4383429067, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨130026034, 214990848⟩, false, 15, 15⟩,
     ⟨⟨1461143035, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1040208274, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r3968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4680937234 7739670528 :=
  path (face J) hinv route11r3968 (by decide +kernel)

/-- Row (2,11), `t = 3997 + 6561z`: buyer `4715147026 + 7739670528z`. -/
def route11r3997 : Chain :=
  ⟨⟨4715147026, 7739670528⟩, 17,
    [⟨⟨367955380, 603979776⟩, true, 26, 26⟩,
     ⟨⟨68991634, 113246208⟩, false, 22, 22⟩,
     ⟨⟨310462354, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1397080594, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨2483698843, 4076863488⟩, true, 24, 24⟩], 17⟩

theorem row11r3997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4715147026 7739670528 :=
  path (face J) hinv route11r3997 (by decide +kernel)

/-- Row (2,11), `t = 4054 + 6561z`: buyer `4782386962 + 7739670528z`. -/
def route11r4054 : Chain :=
  ⟨⟨4782386962, 7739670528⟩, 17,
    [⟨⟨2985620635, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r4054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4782386962 7739670528 :=
  path (face J) hinv route11r4054 (by decide +kernel)

/-- Row (2,11), `t = 4074 + 6561z`: buyer `4805979922 + 7739670528z`. -/
def route11r4074 : Chain :=
  ⟨⟨4805979922, 7739670528⟩, 17,
    [⟨⟨1265772475, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1423994059, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1500174811, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1500174802, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r4074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4805979922 7739670528 :=
  path (face J) hinv route11r4074 (by decide +kernel)

/-- Row (2,11), `t = 4092 + 6561z`: buyer `4827213586 + 7739670528z`. -/
def route11r4092 : Chain :=
  ⟨⟨4827213586, 7739670528⟩, 17,
    [⟨⟨565051060, 905969664⟩, true, 25, 25⟩,
     ⟨⟨188350354, 301989888⟩, false, 25, 25⟩,
     ⟨⟨3814094683, 6115295232⟩, true, 23, 23⟩], 17⟩

theorem row11r4092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4827213586 7739670528 :=
  path (face J) hinv route11r4092 (by decide +kernel)

/-- Row (2,11), `t = 4183 + 6561z`: buyer `4934561554 + 7739670528z`. -/
def route11r4183 : Chain :=
  ⟨⟨4934561554, 7739670528⟩, 17,
    [⟨⟨1949456395, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1540311220, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3080622484, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r4183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4934561554 7739670528 :=
  path (face J) hinv route11r4183 (by decide +kernel)

/-- Row (2,11), `t = 4229 + 6561z`: buyer `4988825362 + 7739670528z`. -/
def route11r4229 : Chain :=
  ⟨⟨4988825362, 7739670528⟩, 17,
    [⟨⟨415735444, 644972544⟩, true, 15, 15⟩,
     ⟨⟨3114499186, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨656964667, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1403107156, 2176782336⟩, true, 12, 12⟩,
     ⟨⟨1108627858, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r4229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4988825362 7739670528 :=
  path (face J) hinv route11r4229 (by decide +kernel)

/-- Row (2,11), `t = 4236 + 6561z`: buyer `4997082898 + 7739670528z`. -/
def route11r4236 : Chain :=
  ⟨⟨4997082898, 7739670528⟩, 17,
    [⟨⟨3509610994, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨234238258, 362797056⟩, false, 11, 11⟩,
     ⟨⟨1559827090, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3119654251, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r4236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4997082898 7739670528 :=
  path (face J) hinv route11r4236 (by decide +kernel)

/-- Row (2,11), `t = 4321 + 6561z`: buyer `5097352978 + 7739670528z`. -/
def route11r4321 : Chain :=
  ⟨⟨5097352978, 7739670528⟩, 17,
    [⟨⟨795563083, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨397781524, 603979776⟩, false, 26, 26⟩,
     ⟨⟨795563092, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r4321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5097352978 7739670528 :=
  path (face J) hinv route11r4321 (by decide +kernel)

/-- Row (2,11), `t = 4335 + 6561z`: buyer `5113868050 + 7739670528z`. -/
def route11r4335 : Chain :=
  ⟨⟨5113868050, 7739670528⟩, 17,
    [⟨⟨2693724715, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3192562738, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3591632980, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨4040587099, 6115295232⟩, true, 23, 23⟩], 17⟩

theorem row11r4335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5113868050 7739670528 :=
  path (face J) hinv route11r4335 (by decide +kernel)

/-- Row (2,11), `t = 4472 + 6561z`: buyer `5275479826 + 7739670528z`. -/
def route11r4472 : Chain :=
  ⟨⟨5275479826, 7739670528⟩, 17,
    [⟨⟨823364020, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨154380754, 226492416⟩, false, 23, 23⟩,
     ⟨⟨1172328850, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r4472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5275479826 7739670528 :=
  path (face J) hinv route11r4472 (by decide +kernel)

/-- Row (2,11), `t = 4547 + 6561z`: buyer `5363953426 + 7739670528z`. -/
def route11r4547 : Chain :=
  ⟨⟨5363953426, 7739670528⟩, 17,
    [⟨⟨4767958603, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨44147755, 63700992⟩, false, 18, 18⟩,
     ⟨⟨19621234, 28311552⟩, true, 20, 20⟩,
     ⟨⟨3348689716, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r4547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5363953426 7739670528 :=
  path (face J) hinv route11r4547 (by decide +kernel)

/-- Row (2,11), `t = 4578 + 6561z`: buyer `5400522514 + 7739670528z`. -/
def route11r4578 : Chain :=
  ⟨⟨5400522514, 7739670528⟩, 17,
    [⟨⟨2844719659, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨100009675, 143327232⟩, false, 16, 16⟩,
     ⟨⟨1200116107, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3371519602, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4267079515, 6115295232⟩, true, 23, 23⟩], 17⟩

theorem row11r4578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5400522514 7739670528 :=
  path (face J) hinv route11r4578 (by decide +kernel)

/-- Row (2,11), `t = 4634 + 6561z`: buyer `5466582802 + 7739670528z`. -/
def route11r4634 : Chain :=
  ⟨⟨5466582802, 7739670528⟩, 17,
    [⟨⟨4612429234, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨1919677906, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1706380363, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3839356180, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨33744331, 47775744⟩, true, 16, 16⟩,
     ⟨⟨1214796178, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r4634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5466582802 7739670528 :=
  path (face J) hinv route11r4634 (by decide +kernel)

/-- Row (2,11), `t = 4751 + 6561z`: buyer `5604601618 + 7739670528z`. -/
def route11r4751 : Chain :=
  ⟨⟨5604601618, 7739670528⟩, 17,
    [⟨⟨467050132, 644972544⟩, true, 15, 15⟩,
     ⟨⟨3498925195, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1245467026, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r4751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5604601618 7739670528 :=
  path (face J) hinv route11r4751 (by decide +kernel)

/-- Row (2,11), `t = 4795 + 6561z`: buyer `5656506130 + 7739670528z`. -/
def route11r4795 : Chain :=
  ⟨⟨5656506130, 7739670528⟩, 17,
    [⟨⟨1986372523, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5296993138, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨372444850, 509607936⟩, false, 21, 21⟩,
     ⟨⟨82765522, 113246208⟩, true, 22, 22⟩,
     ⟨⟨441416116, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r4795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5656506130 7739670528 :=
  path (face J) hinv route11r4795 (by decide +kernel)

/-- Row (2,11), `t = 4832 + 6561z`: buyer `5700153106 + 7739670528z`. -/
def route11r4832 : Chain :=
  ⟨⟨5700153106, 7739670528⟩, 17,
    [⟨⟨475012756, 644972544⟩, true, 15, 15⟩,
     ⟨⟨950025547, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨3558577627, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1334466676, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1334466388, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨375318667, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1266700690, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r4832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5700153106 7739670528 :=
  path (face J) hinv route11r4832 (by decide +kernel)

/-- Row (2,11), `t = 5095 + 6561z`: buyer `6010400530 + 7739670528z`. -/
def route11r5095 : Chain :=
  ⟨⟨6010400530, 7739670528⟩, 17,
    [⟨⟨3561718834, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨175887307, 226492416⟩, false, 23, 23⟩,
     ⟨⟨890429716, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨1876131730, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r5095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6010400530 7739670528 :=
  path (face J) hinv route11r5095 (by decide +kernel)

/-- Row (2,11), `t = 5257 + 6561z`: buyer `6201503506 + 7739670528z`. -/
def route11r5257 : Chain :=
  ⟨⟨6201503506, 7739670528⟩, 17,
    [⟨⟨3871568107, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r5257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6201503506 7739670528 :=
  path (face J) hinv route11r5257 (by decide +kernel)

/-- Row (2,11), `t = 5309 + 6561z`: buyer `6262845202 + 7739670528z`. -/
def route11r5309 : Chain :=
  ⟨⟨6262845202, 7739670528⟩, 17,
    [⟨⟨521903764, 644972544⟩, true, 15, 15⟩,
     ⟨⟨3909863467, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3909863476, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨977465899, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1565711371, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1391743378, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r5309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6262845202 7739670528 :=
  path (face J) hinv route11r5309 (by decide +kernel)

/-- Row (2,11), `t = 5362 + 6561z`: buyer `6325366546 + 7739670528z`. -/
def route11r5362 : Chain :=
  ⟨⟨6325366546, 7739670528⟩, 17,
    [⟨⟨4997820475, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1974447595, 2415919104⟩, true, 28, 28⟩], 17⟩

theorem row11r5362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6325366546 7739670528 :=
  path (face J) hinv route11r5362 (by decide +kernel)

/-- Row (2,11), `t = 5399 + 6561z`: buyer `6369013522 + 7739670528z`. -/
def route11r5399 : Chain :=
  ⟨⟨6369013522, 7739670528⟩, 17,
    [⟨⟨3976143787, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1415336338, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r5399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6369013522 7739670528 :=
  path (face J) hinv route11r5399 (by decide +kernel)

/-- Row (2,11), `t = 5406 + 6561z`: buyer `6377271058 + 7739670528z`. -/
def route11r5406 : Chain :=
  ⟨⟨6377271058, 7739670528⟩, 17,
    [⟨⟨5380822450, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨1990649458, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2519415730, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1679610484, 2038431744⟩, false, 23, 23⟩], 17⟩

theorem row11r5406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6377271058 7739670528 :=
  path (face J) hinv route11r5406 (by decide +kernel)

/-- Row (2,11), `t = 5433 + 6561z`: buyer `6409121554 + 7739670528z`. -/
def route11r5433 : Chain :=
  ⟨⟨6409121554, 7739670528⟩, 17,
    [⟨⟨250073938, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1500443668, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1000296235, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨29671858, 35831808⟩, false, 14, 14⟩,
     ⟨⟨2000591515, 2415919104⟩, true, 28, 28⟩], 17⟩

theorem row11r5433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6409121554 7739670528 :=
  path (face J) hinv route11r5433 (by decide +kernel)

/-- Row (2,11), `t = 5439 + 6561z`: buyer `6416199442 + 7739670528z`. -/
def route11r5439 : Chain :=
  ⟨⟨6416199442, 7739670528⟩, 17,
    [⟨⟨6008402548, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨375525163, 452984832⟩, true, 24, 24⟩,
     ⟨⟨46940635, 56623104⟩, true, 21, 21⟩,
     ⟨⟨4005601723, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r5439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6416199442 7739670528 :=
  path (face J) hinv route11r5439 (by decide +kernel)

/-- Row (2,11), `t = 5507 + 6561z`: buyer `6496415506 + 7739670528z`. -/
def route11r5507 : Chain :=
  ⟨⟨6496415506, 7739670528⟩, 17,
    [⟨⟨541367956, 644972544⟩, true, 15, 15⟩,
     ⟨⟨1140660082, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨5774591764, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨253479979, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1443647890, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r5507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6496415506 7739670528 :=
  path (face J) hinv route11r5507 (by decide +kernel)

/-- Row (2,11), `t = 5511 + 6561z`: buyer `6501134098 + 7739670528z`. -/
def route11r5511 : Chain :=
  ⟨⟨6501134098, 7739670528⟩, 17,
    [⟨⟨3424465675, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨304740658, 362797056⟩, false, 11, 11⟩,
     ⟨⟨4058625970, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1284174676, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1521984754, 1811939328⟩, false, 26, 26⟩], 17⟩

theorem row11r5511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6501134098 7739670528 :=
  path (face J) hinv route11r5511 (by decide +kernel)

/-- Row (2,11), `t = 5568 + 6561z`: buyer `6568374034 + 7739670528z`. -/
def route11r5568 : Chain :=
  ⟨⟨6568374034, 7739670528⟩, 17,
    [⟨⟨2306589490, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4100603572, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r5568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6568374034 7739670528 :=
  path (face J) hinv route11r5568 (by decide +kernel)

/-- Row (2,11), `t = 5642 + 6561z`: buyer `6655667986 + 7739670528z`. -/
def route11r5642 : Chain :=
  ⟨⟨6655667986, 7739670528⟩, 17,
    [⟨⟨554638996, 644972544⟩, true, 15, 15⟩,
     ⟨⟨129846898, 150994944⟩, true, 24, 24⟩,
     ⟨⟨519387634, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2077550002, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1479037330, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r5642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6655667986 7739670528 :=
  path (face J) hinv route11r5642 (by decide +kernel)

/-- Row (2,11), `t = 5803 + 6561z`: buyer `6845591314 + 7739670528z`. -/
def route11r5803 : Chain :=
  ⟨⟨6845591314, 7739670528⟩, 17,
    [⟨⟨4273668955, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r5803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6845591314 7739670528 :=
  path (face J) hinv route11r5803 (by decide +kernel)

/-- Row (2,11), `t = 5833 + 6561z`: buyer `6880980754 + 7739670528z`. -/
def route11r5833 : Chain :=
  ⟨⟨6880980754, 7739670528⟩, 17,
    [⟨⟨4832732683, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1812274804, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨254851147, 286654464⟩, true, 17, 17⟩,
     ⟨⟨2718412363, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2147881204, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r5833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6880980754 7739670528 :=
  path (face J) hinv route11r5833 (by decide +kernel)

/-- Row (2,11), `t = 5849 + 6561z`: buyer `6899855122 + 7739670528z`. -/
def route11r5849 : Chain :=
  ⟨⟨6899855122, 7739670528⟩, 17,
    [⟨⟨574987924, 644972544⟩, true, 15, 15⟩,
     ⟨⟨4307545675, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨403832395, 452984832⟩, false, 24, 24⟩,
     ⟨⟨4307545522, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨42591691, 47775744⟩, true, 16, 16⟩,
     ⟨⟨1533301138, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r5849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6899855122 7739670528 :=
  path (face J) hinv route11r5849 (by decide +kernel)

/-- Row (2,11), `t = 5856 + 6561z`: buyer `6908112658 + 7739670528z`. -/
def route11r5856 : Chain :=
  ⟨⟨6908112658, 7739670528⟩, 17,
    [⟨⟨6469051051, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4312700722, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r5856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6908112658 7739670528 :=
  path (face J) hinv route11r5856 (by decide +kernel)

/-- Row (2,11), `t = 5874 + 6561z`: buyer `6929346322 + 7739670528z`. -/
def route11r5874 : Chain :=
  ⟨⟨6929346322, 7739670528⟩, 17,
    [⟨⟨4325956795, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4325956786, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨5475039067, 6115295232⟩, true, 23, 23⟩], 17⟩

theorem row11r5874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6929346322 7739670528 :=
  path (face J) hinv route11r5874 (by decide +kernel)

/-- Row (2,11), `t = 5914 + 6561z`: buyer `6976532242 + 7739670528z`. -/
def route11r5914 : Chain :=
  ⟨⟨6976532242, 7739670528⟩, 17,
    [⟨⟨5886449074, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨3266561044, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2756161099, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨153120043, 169869312⟩, true, 21, 21⟩,
     ⟨⟨4355414731, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r5914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6976532242 7739670528 :=
  path (face J) hinv route11r5914 (by decide +kernel)

/-- Row (2,11), `t = 5927 + 6561z`: buyer `6991867666 + 7739670528z`. -/
def route11r5927 : Chain :=
  ⟨⟨6991867666, 7739670528⟩, 17,
    [⟨⟨582655636, 644972544⟩, true, 15, 15⟩,
     ⟨⟨2182494322, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3273741460, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨4364988562, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2455306066, 2717908992⟩, false, 25, 25⟩], 17⟩

theorem row11r5927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6991867666 7739670528 :=
  path (face J) hinv route11r5927 (by decide +kernel)

/-- Row (2,11), `t = 5932 + 6561z`: buyer `6997765906 + 7739670528z`. -/
def route11r5932 : Chain :=
  ⟨⟨6997765906, 7739670528⟩, 17,
    [⟨⟨5904364978, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨4368670795, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4368670804, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r5932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6997765906 7739670528 :=
  path (face J) hinv route11r5932 (by decide +kernel)

/-- Row (2,11), `t = 6003 + 6561z`: buyer `7081520914 + 7739670528z`. -/
def route11r6003 : Chain :=
  ⟨⟨7081520914, 7739670528⟩, 17,
    [⟨⟨2098228402, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨331946290, 362797056⟩, false, 11, 11⟩,
     ⟨⟨6631437844, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨828929746, 905969664⟩, true, 25, 25⟩,
     ⟨⟨4420958644, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r6003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7081520914 7739670528 :=
  path (face J) hinv route11r6003 (by decide +kernel)

/-- Row (2,11), `t = 6012 + 6561z`: buyer `7092137746 + 7739670528z`. -/
def route11r6012 : Chain :=
  ⟨⟨7092137746, 7739670528⟩, 17,
    [⟨⟨933944059, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨207543124, 226492416⟩, true, 23, 23⟩,
     ⟨⟨6641383636, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1106896690, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨6641380018, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r6012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7092137746 7739670528 :=
  path (face J) hinv route11r6012 (by decide +kernel)

/-- Row (2,11), `t = 6038 + 6561z`: buyer `7122808594 + 7739670528z`. -/
def route11r6038 : Chain :=
  ⟨⟨7122808594, 7739670528⟩, 17,
    [⟨⟨593567380, 644972544⟩, true, 15, 15⟩,
     ⟨⟨2223367156, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4446734356, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3751931467, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨833762548, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1582846354, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r6038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7122808594 7739670528 :=
  path (face J) hinv route11r6038 (by decide +kernel)

/-- Row (2,11), `t = 6155 + 6561z`: buyer `7260827410 + 7739670528z`. -/
def route11r6155 : Chain :=
  ⟨⟨7260827410, 7739670528⟩, 17,
    [⟨⟨6799348171, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4532898772, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨5099511115, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨3399674068, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨350155, 373248⟩, false, 9, 9⟩,
     ⟨⟨53119819, 56623104⟩, true, 21, 21⟩,
     ⟨⟨2266449355, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1613517202, 1719926784⟩, false, 18, 18⟩], 17⟩

theorem row11r6155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7260827410 7739670528 :=
  path (face J) hinv route11r6155 (by decide +kernel)

/-- Row (2,11), `t = 6225 + 6561z`: buyer `7343402770 + 7739670528z`. -/
def route11r6225 : Chain :=
  ⟨⟨7343402770, 7739670528⟩, 17,
    [⟨⟨3438337627, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨135988939, 143327232⟩, true, 16, 16⟩,
     ⟨⟨4584450196, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r6225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7343402770 7739670528 :=
  path (face J) hinv route11r6225 (by decide +kernel)

/-- Row (2,11), `t = 6303 + 6561z`: buyer `7435415314 + 7739670528z`. -/
def route11r6303 : Chain :=
  ⟨⟨7435415314, 7739670528⟩, 17,
    [⟨⟨6962839723, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨870354964, 905969664⟩, true, 25, 25⟩,
     ⟨⟨2151451, 2239488⟩, false, 10, 10⟩,
     ⟨⟨2320946587, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r6303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7435415314 7739670528 :=
  path (face J) hinv route11r6303 (by decide +kernel)

/-- Row (2,11), `t = 6403 + 6561z`: buyer `7553380114 + 7739670528z`. -/
def route11r6403 : Chain :=
  ⟨⟨7553380114, 7739670528⟩, 17,
    [⟨⟨4715537995, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7073307028, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r6403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7553380114 7739670528 :=
  path (face J) hinv route11r6403 (by decide +kernel)

/-- Row (2,11), `t = 6427 + 6561z`: buyer `7581691666 + 7739670528z`. -/
def route11r6427 : Chain :=
  ⟨⟨7581691666, 7739670528⟩, 17,
    [⟨⟨6397052338, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨2366606386, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨499206034, 509607936⟩, false, 21, 21⟩,
     ⟨⟨2246427154, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨3993648283, 4076863488⟩, true, 24, 24⟩], 17⟩

theorem row11r6427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7581691666 7739670528 :=
  path (face J) hinv route11r6427 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row11
