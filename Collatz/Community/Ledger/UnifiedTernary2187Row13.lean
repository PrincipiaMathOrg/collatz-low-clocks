import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-2187 lines on row (2,13): 50 new classes

Formalizes the 50 new exact face-price Bottom-helper paths of
n-65b3327148 on row (2,13) at `t = 10, 11, 64, 101, 139, 162, 230, 246, 269, 279, 324, 333, 335, 412, 503, 647, 671, 839, 866, 876, 891, 924, 998, 1008, 1046, 1048, 1053, 1062, 1091, 1187, 1214, 1217, 1310, 1321, 1413, 1433, 1524, 1605, 1615, 1652, 1705, 1727, 1782, 1797, 1850, 1893, 2030, 2067, 2138, 2142 (mod 2187)`, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
50 whole ternary progressions only (each 1/2187 of the row
parameter, not lifts of the mod-729 classes, which are excluded):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. Row (2,14) mod 2187 is not
included. -/

namespace CollatzConjecture.UnifiedTernary2187Row13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,13), `t = 10 + 2187z`: buyer `51408658 + 10319560704z`. -/
def route13r10 : Chain :=
  ⟨⟨51408658, 10319560704⟩, 19,
    [⟨⟨40619188, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨12035314, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r10_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51408658 10319560704 :=
  path (face J) hinv route13r10 (by decide +kernel)

/-- Row (2,13), `t = 11 + 2187z`: buyer `56127250 + 10319560704z`. -/
def route13r11 : Chain :=
  ⟨⟨56127250, 10319560704⟩, 19,
    [⟨⟨26638516, 4897760256⟩, false, 10, 10⟩,
     ⟨⟨39419956, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨52559947, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r11_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56127250 10319560704 :=
  path (face J) hinv route13r11 (by decide +kernel)

/-- Row (2,13), `t = 64 + 2187z`: buyer `306212626 + 10319560704z`. -/
def route13r64 : Chain :=
  ⟨⟨306212626, 10319560704⟩, 19,
    [⟨⟨80648587, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨68047282, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨5040523, 169869312⟩, false, 21, 21⟩,
     ⟨⟨143375275, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r64_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306212626 10319560704 :=
  path (face J) hinv route13r64 (by decide +kernel)

/-- Row (2,13), `t = 101 + 2187z`: buyer `480800530 + 10319560704z`. -/
def route13r101 : Chain :=
  ⟨⟨480800530, 10319560704⟩, 19,
    [⟨⟨225121051, 4831838208⟩, true, 29, 29⟩], 19⟩

theorem row13r101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 480800530 10319560704 :=
  path (face J) hinv route13r101 (by decide +kernel)

/-- Row (2,13), `t = 139 + 2187z`: buyer `660107026 + 10319560704z`. -/
def route13r139 : Chain :=
  ⟨⟨660107026, 10319560704⟩, 19,
    [⟨⟨618152347, 9663676416⟩, true, 30, 30⟩], 19⟩

theorem row13r139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 660107026 10319560704 :=
  path (face J) hinv route13r139 (by decide +kernel)

/-- Row (2,13), `t = 162 + 2187z`: buyer `768634642 + 10319560704z`. -/
def route13r162 : Chain :=
  ⟨⟨768634642, 10319560704⟩, 19,
    [⟨⟨719782228, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18978580, 254803968⟩, false, 20, 20⟩,
     ⟨⟨5623291, 75497472⟩, true, 23, 23⟩,
     ⟨⟨170807698, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 768634642 10319560704 :=
  path (face J) hinv route13r162 (by decide +kernel)

/-- Row (2,13), `t = 230 + 2187z`: buyer `1089498898 + 10319560704z`. -/
def route13r230 : Chain :=
  ⟨⟨1089498898, 10319560704⟩, 19,
    [⟨⟨510126580, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨191297467, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1020253195, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1089498898 10319560704 :=
  path (face J) hinv route13r230 (by decide +kernel)

/-- Row (2,13), `t = 246 + 2187z`: buyer `1164996370 + 10319560704z`. -/
def route13r246 : Chain :=
  ⟨⟨1164996370, 10319560704⟩, 19,
    [⟨⟨545476123, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1164996370 10319560704 :=
  path (face J) hinv route13r246 (by decide +kernel)

/-- Row (2,13), `t = 269 + 2187z`: buyer `1273523986 + 10319560704z`. -/
def route13r269 : Chain :=
  ⟨⟨1273523986, 10319560704⟩, 19,
    [⟨⟨1074535858, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨377340436, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨596291122, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨754680754, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨298145458, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨447218299, 3623878656⟩, false, 27, 27⟩], 19⟩

theorem row13r269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1273523986 10319560704 :=
  path (face J) hinv route13r269 (by decide +kernel)

/-- Row (2,13), `t = 279 + 2187z`: buyer `1320709906 + 10319560704z`. -/
def route13r279 : Chain :=
  ⟨⟨1320709906, 10319560704⟩, 19,
    [⟨⟨36686386, 286654464⟩, true, 17, 17⟩,
     ⟨⟨1043524018, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1173964564, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨226459, 1769472⟩, true, 16, 16⟩,
     ⟨⟨77297995, 603979776⟩, true, 26, 26⟩,
     ⟨⟨293491090, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1320709906 10319560704 :=
  path (face J) hinv route13r279 (by decide +kernel)

/-- Row (2,13), `t = 324 + 2187z`: buyer `1533046546 + 10319560704z`. -/
def route13r324 : Chain :=
  ⟨⟨1533046546, 10319560704⟩, 19,
    [⟨⟨42584626, 286654464⟩, true, 17, 17⟩,
     ⟨⟨227118043, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨22431412, 150994944⟩, true, 24, 24⟩,
     ⟨⟨89725618, 603979776⟩, false, 26, 26⟩,
     ⟨⟨340677010, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1533046546 10319560704 :=
  path (face J) hinv route13r324 (by decide +kernel)

/-- Row (2,13), `t = 333 + 2187z`: buyer `1575513874 + 10319560704z`. -/
def route13r333 : Chain :=
  ⟨⟨1575513874, 10319560704⟩, 19,
    [⟨⟨43764274, 286654464⟩, true, 17, 17⟩,
     ⟨⟨1475378443, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨138316699, 905969664⟩, false, 25, 25⟩,
     ⟨⟨350114194, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1575513874 10319560704 :=
  path (face J) hinv route13r333 (by decide +kernel)

/-- Row (2,13), `t = 335 + 2187z`: buyer `1584951058 + 10319560704z`. -/
def route13r335 : Chain :=
  ⟨⟨1584951058, 10319560704⟩, 19,
    [⟨⟨834871339, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨742107979, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨185526964, 1207959552⟩, false, 27, 27⟩], 19⟩

theorem row13r335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1584951058 10319560704 :=
  path (face J) hinv route13r335 (by decide +kernel)

/-- Row (2,13), `t = 412 + 2187z`: buyer `1948282642 + 10319560704z`. -/
def route13r412 : Chain :=
  ⟨⟨1948282642, 10319560704⟩, 19,
    [⟨⟨1824454891, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1948282642 10319560704 :=
  path (face J) hinv route13r412 (by decide +kernel)

/-- Row (2,13), `t = 503 + 2187z`: buyer `2377674514 + 10319560704z`. -/
def route13r503 : Chain :=
  ⟨⟨2377674514, 10319560704⟩, 19,
    [⟨⟨2226555739, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2377674514 10319560704 :=
  path (face J) hinv route13r503 (by decide +kernel)

/-- Row (2,13), `t = 647 + 2187z`: buyer `3057151762 + 10319560704z`. -/
def route13r647 : Chain :=
  ⟨⟨3057151762, 10319560704⟩, 19,
    [⟨⟨1207763659, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1431423595, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3057151762 10319560704 :=
  path (face J) hinv route13r647 (by decide +kernel)

/-- Row (2,13), `t = 671 + 2187z`: buyer `3170397970 + 10319560704z`. -/
def route13r671 : Chain :=
  ⟨⟨3170397970, 10319560704⟩, 19,
    [⟨⟨2675023282, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨2968895755, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9785179, 31850496⟩, true, 17, 17⟩,
     ⟨⟨556667956, 1811939328⟩, false, 26, 26⟩], 19⟩

theorem row13r671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3170397970 10319560704 :=
  path (face J) hinv route13r671 (by decide +kernel)

/-- Row (2,13), `t = 839 + 2187z`: buyer `3963121426 + 10319560704z`. -/
def route13r839 : Chain :=
  ⟨⟨3963121426, 10319560704⟩, 19,
    [⟨⟨3343883698, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨521892532, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨927808948, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3963121426 10319560704 :=
  path (face J) hinv route13r839 (by decide +kernel)

/-- Row (2,13), `t = 866 + 2187z`: buyer `4090523410 + 10319560704z`. -/
def route13r866 : Chain :=
  ⟨⟨4090523410, 10319560704⟩, 19,
    [⟨⟨2154678994, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨179556571, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1915270219, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4090523410 10319560704 :=
  path (face J) hinv route13r866 (by decide +kernel)

/-- Row (2,13), `t = 876 + 2187z`: buyer `4137709330 + 10319560704z`. -/
def route13r876 : Chain :=
  ⟨⟨4137709330, 10319560704⟩, 19,
    [⟨⟨3677963851, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨8513803, 21233664⟩, true, 18, 18⟩,
     ⟨⟨121085227, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2179534132, 5435817984⟩, false, 26, 26⟩], 19⟩

theorem row13r876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4137709330 10319560704 :=
  path (face J) hinv route13r876 (by decide +kernel)

/-- Row (2,13), `t = 891 + 2187z`: buyer `4208488210 + 10319560704z`. -/
def route13r891 : Chain :=
  ⟨⟨4208488210, 10319560704⟩, 19,
    [⟨⟨116902450, 286654464⟩, true, 17, 17⟩,
     ⟨⟨492625963, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨935219602, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4208488210 10319560704 :=
  path (face J) hinv route13r891 (by decide +kernel)

/-- Row (2,13), `t = 924 + 2187z`: buyer `4364201746 + 10319560704z`. -/
def route13r924 : Chain :=
  ⟨⟨4364201746, 10319560704⟩, 19,
    [⟨⟨4086824491, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1532559124, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨4086824500, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4364201746 10319560704 :=
  path (face J) hinv route13r924 (by decide +kernel)

/-- Row (2,13), `t = 998 + 2187z`: buyer `4713377554 + 10319560704z`. -/
def route13r998 : Chain :=
  ⟨⟨4713377554, 10319560704⟩, 19,
    [⟨⟨3976912306, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨1396556308, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨4413807730, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨551725867, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4602907, 10077696⟩, true, 9, 9⟩,
     ⟨⟨1655177851, 3623878656⟩, false, 27, 27⟩], 19⟩

theorem row13r998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4713377554 10319560704 :=
  path (face J) hinv route13r998 (by decide +kernel)

/-- Row (2,13), `t = 1008 + 2187z`: buyer `4760563474 + 10319560704z`. -/
def route13r1008 : Chain :=
  ⟨⟨4760563474, 10319560704⟩, 19,
    [⟨⟨132237874, 286654464⟩, true, 17, 17⟩,
     ⟨⟨3761433010, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4231612180, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨34828075, 75497472⟩, false, 23, 23⟩,
     ⟨⟨1057902994, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r1008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4760563474 10319560704 :=
  path (face J) hinv route13r1008 (by decide +kernel)

/-- Row (2,13), `t = 1046 + 2187z`: buyer `4939869970 + 10319560704z`. -/
def route13r1046 : Chain :=
  ⟨⟨4939869970, 10319560704⟩, 19,
    [⟨⟨1156476187, 2415919104⟩, true, 28, 28⟩], 19⟩

theorem row13r1046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4939869970 10319560704 :=
  path (face J) hinv route13r1046 (by decide +kernel)

/-- Row (2,13), `t = 1048 + 2187z`: buyer `4949307154 + 10319560704z`. -/
def route13r1048 : Chain :=
  ⟨⟨4949307154, 10319560704⟩, 19,
    [⟨⟨579342763, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1099846027, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨231998770, 483729408⟩, false, 13, 13⟩,
     ⟨⟨325880299, 679477248⟩, false, 23, 23⟩,
     ⟨⟨3299538034, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3910563595, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2317371067, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r1048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4949307154 10319560704 :=
  path (face J) hinv route13r1048 (by decide +kernel)

/-- Row (2,13), `t = 1053 + 2187z`: buyer `4972900114 + 10319560704z`. -/
def route13r1053 : Chain :=
  ⟨⟨4972900114, 10319560704⟩, 19,
    [⟨⟨138136114, 286654464⟩, true, 17, 17⟩,
     ⟨⟨736725979, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨4656835819, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1964602612, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1746313435, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1105088914, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r1053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4972900114 10319560704 :=
  path (face J) hinv route13r1053 (by decide +kernel)

/-- Row (2,13), `t = 1062 + 2187z`: buyer `5015367442 + 10319560704z`. -/
def route13r1062 : Chain :=
  ⟨⟨5015367442, 10319560704⟩, 19,
    [⟨⟨139315762, 286654464⟩, true, 17, 17⟩,
     ⟨⟨417947284, 859963392⟩, false, 17, 17⟩,
     ⟨⟨705286036, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨4696603732, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨330229972, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1114526098, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r1062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5015367442 10319560704 :=
  path (face J) hinv route13r1062 (by decide +kernel)

/-- Row (2,13), `t = 1091 + 2187z`: buyer `5152206610 + 10319560704z`. -/
def route13r1091 : Chain :=
  ⟨⟨5152206610, 10319560704⟩, 19,
    [⟨⟨1356959764, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2412372916, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r1091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5152206610 10319560704 :=
  path (face J) hinv route13r1091 (by decide +kernel)

/-- Row (2,13), `t = 1187 + 2187z`: buyer `5605191442 + 10319560704z`. -/
def route13r1187 : Chain :=
  ⟨⟨5605191442, 10319560704⟩, 19,
    [⟨⟨553599154, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨2624470066, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r1187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5605191442 10319560704 :=
  path (face J) hinv route13r1187 (by decide +kernel)

/-- Row (2,13), `t = 1214 + 2187z`: buyer `5732593426 + 10319560704z`. -/
def route13r1214 : Chain :=
  ⟨⟨5732593426, 10319560704⟩, 19,
    [⟨⟨188727355, 339738624⟩, true, 22, 22⟩,
     ⟨⟨5368244779, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r1214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5732593426 10319560704 :=
  path (face J) hinv route13r1214 (by decide +kernel)

/-- Row (2,13), `t = 1217 + 2187z`: buyer `5746749202 + 10319560704z`. -/
def route13r1217 : Chain :=
  ⟨⟨5746749202, 10319560704⟩, 19,
    [⟨⟨1009031410, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨5381500852, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r1217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5746749202 10319560704 :=
  path (face J) hinv route13r1217 (by decide +kernel)

/-- Row (2,13), `t = 1310 + 2187z`: buyer `6185578258 + 10319560704z`. -/
def route13r1310 : Chain :=
  ⟨⟨6185578258, 10319560704⟩, 19,
    [⟨⟨203640436, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2896219540, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r1310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6185578258 10319560704 :=
  path (face J) hinv route13r1310 (by decide +kernel)

/-- Row (2,13), `t = 1321 + 2187z`: buyer `6237482770 + 10319560704z`. -/
def route13r1321 : Chain :=
  ⟨⟨6237482770, 10319560704⟩, 19,
    [⟨⟨365065291, 603979776⟩, true, 26, 26⟩,
     ⟨⟨273798955, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1095195826, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1460261170, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4380783508, 7247757312⟩, false, 28, 28⟩], 19⟩

theorem row13r1321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6237482770 10319560704 :=
  path (face J) hinv route13r1321 (by decide +kernel)

/-- Row (2,13), `t = 1413 + 2187z`: buyer `6671593234 + 10319560704z`. -/
def route13r1413 : Chain :=
  ⟨⟨6671593234, 10319560704⟩, 19,
    [⟨⟨185322034, 286654464⟩, true, 17, 17⟩,
     ⟨⟨5271382324, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1561891060, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨494192116, 764411904⟩, false, 20, 20⟩,
     ⟨⟨2635691275, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨78182731, 120932352⟩, false, 11, 11⟩,
     ⟨⟨2965152340, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨6515227, 10077696⟩, true, 9, 9⟩,
     ⟨⟨1482576274, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r1413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6671593234 10319560704 :=
  path (face J) hinv route13r1413 (by decide +kernel)

/-- Row (2,13), `t = 1433 + 2187z`: buyer `6765965074 + 10319560704z`. -/
def route13r1433 : Chain :=
  ⟨⟨6765965074, 10319560704⟩, 19,
    [⟨⟨6335938027, 9663676416⟩, true, 30, 30⟩], 19⟩

theorem row13r1433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6765965074 10319560704 :=
  path (face J) hinv route13r1433 (by decide +kernel)

/-- Row (2,13), `t = 1524 + 2187z`: buyer `7195356946 + 10319560704z`. -/
def route13r1524 : Chain :=
  ⟨⟨7195356946, 10319560704⟩, 19,
    [⟨⟨6395872843, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨6738038875, 9663676416⟩, true, 30, 30⟩], 19⟩

theorem row13r1524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7195356946 10319560704 :=
  path (face J) hinv route13r1524 (by decide +kernel)

/-- Row (2,13), `t = 1605 + 2187z`: buyer `7577562898 + 10319560704z`. -/
def route13r1605 : Chain :=
  ⟨⟨7577562898, 10319560704⟩, 19,
    [⟨⟨6735611467, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨443497051, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1122601915, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨3367805716, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3991473460, 5435817984⟩, false, 26, 26⟩], 19⟩

theorem row13r1605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7577562898 10319560704 :=
  path (face J) hinv route13r1605 (by decide +kernel)

/-- Row (2,13), `t = 1615 + 2187z`: buyer `7624748818 + 10319560704z`. -/
def route13r1615 : Chain :=
  ⟨⟨7624748818, 10319560704⟩, 19,
    [⟨⟨5355104788, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨188265403, 254803968⟩, false, 20, 20⟩,
     ⟨⟨7140139723, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r1615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7624748818 10319560704 :=
  path (face J) hinv route13r1615 (by decide +kernel)

/-- Row (2,13), `t = 1652 + 2187z`: buyer `7799336722 + 10319560704z`. -/
def route13r1652 : Chain :=
  ⟨⟨7799336722, 10319560704⟩, 19,
    [⟨⟨7303631275, 9663676416⟩, true, 30, 30⟩], 19⟩

theorem row13r1652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7799336722 10319560704 :=
  path (face J) hinv route13r1652 (by decide +kernel)

/-- Row (2,13), `t = 1705 + 2187z`: buyer `8049422098 + 10319560704z`. -/
def route13r1705 : Chain :=
  ⟨⟨8049422098, 10319560704⟩, 19,
    [⟨⟨795004651, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨3768910939, 4831838208⟩, true, 29, 29⟩], 19⟩

theorem row13r1705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8049422098 10319560704 :=
  path (face J) hinv route13r1705 (by decide +kernel)

/-- Row (2,13), `t = 1727 + 2187z`: buyer `8153231122 + 10319560704z`. -/
def route13r1727 : Chain :=
  ⟨⟨8153231122, 10319560704⟩, 19,
    [⟨⟨6879288754, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨2415772180, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1908758260, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨382182706, 483729408⟩, false, 13, 13⟩,
     ⟨⟨715784338, 905969664⟩, false, 25, 25⟩,
     ⟨⟨2863137403, 3623878656⟩, false, 27, 27⟩], 19⟩

theorem row13r1727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8153231122 10319560704 :=
  path (face J) hinv route13r1727 (by decide +kernel)

/-- Row (2,13), `t = 1782 + 2187z`: buyer `8412753682 + 10319560704z`. -/
def route13r1782 : Chain :=
  ⟨⟨8412753682, 10319560704⟩, 19,
    [⟨⟨233687602, 286654464⟩, true, 17, 17⟩,
     ⟨⟨701062804, 859963392⟩, false, 17, 17⟩,
     ⟨⟨2366086987, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨7878061108, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17310196, 21233664⟩, true, 18, 18⟩,
     ⟨⟨3323557234, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1869500818, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r1782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8412753682 10319560704 :=
  path (face J) hinv route13r1782 (by decide +kernel)

/-- Row (2,13), `t = 1797 + 2187z`: buyer `8483532562 + 10319560704z`. -/
def route13r1797 : Chain :=
  ⟨⟨8483532562, 10319560704⟩, 19,
    [⟨⟨7944341419, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r1797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8483532562 10319560704 :=
  path (face J) hinv route13r1797 (by decide +kernel)

/-- Row (2,13), `t = 1850 + 2187z`: buyer `8733617938 + 10319560704z`. -/
def route13r1850 : Chain :=
  ⟨⟨8733617938, 10319560704⟩, 19,
    [⟨⟨4089266011, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r1850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8733617938 10319560704 :=
  path (face J) hinv route13r1850 (by decide +kernel)

/-- Row (2,13), `t = 1893 + 2187z`: buyer `8936517394 + 10319560704z`. -/
def route13r1893 : Chain :=
  ⟨⟨8936517394, 10319560704⟩, 19,
    [⟨⟨7943571019, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨6129298, 7077888⟩, true, 18, 18⟩,
     ⟨⟨4184267860, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r1893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8936517394 10319560704 :=
  path (face J) hinv route13r1893 (by decide +kernel)

/-- Row (2,13), `t = 2030 + 2187z`: buyer `9582964498 + 10319560704z`. -/
def route13r2030 : Chain :=
  ⟨⟨9582964498, 10319560704⟩, 19,
    [⟨⟨3365211124, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1121737042, 1207959552⟩, false, 27, 27⟩], 19⟩

theorem row13r2030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9582964498 10319560704 :=
  path (face J) hinv route13r2030 (by decide +kernel)

/-- Row (2,13), `t = 2067 + 2187z`: buyer `9757552402 + 10319560704z`. -/
def route13r2067 : Chain :=
  ⟨⟨9757552402, 10319560704⟩, 19,
    [⟨⟨2284346971, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9137387890, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r2067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9757552402 10319560704 :=
  path (face J) hinv route13r2067 (by decide +kernel)

/-- Row (2,13), `t = 2138 + 2187z`: buyer `10092572434 + 10319560704z`. -/
def route13r2138 : Chain :=
  ⟨⟨10092572434, 10319560704⟩, 19,
    [⟨⟨1993594555, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2362778731, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r2138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10092572434 10319560704 :=
  path (face J) hinv route13r2138 (by decide +kernel)

/-- Row (2,13), `t = 2142 + 2187z`: buyer `10111446802 + 10319560704z`. -/
def route13r2142 : Chain :=
  ⟨⟨10111446802, 10319560704⟩, 19,
    [⟨⟨280873522, 286654464⟩, true, 17, 17⟩,
     ⟨⟨7989291442, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8987952916, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨591799339, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2246988178, 2293235712⟩, false, 20, 20⟩], 19⟩

theorem row13r2142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10111446802 10319560704 :=
  path (face J) hinv route13r2142 (by decide +kernel)

end CollatzConjecture.UnifiedTernary2187Row13
