import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-2187 lines on row (2,12): 52 new classes

Formalizes the 52 new exact face-price Bottom-helper paths of
n-9b17a46d88 on row (2,12) at `t = 25, 131, 195, 202, 231, 250, 303, 315, 421, 507, 586, 640, 660, 690, 781, 789, 855, 924, 960, 997, 1000, 1004, 1005, 1014, 1090, 1115, 1117, 1203, 1223, 1282, 1297, 1336, 1342, 1373, 1419, 1518, 1528, 1550, 1555, 1587, 1653, 1689, 1734, 1743, 1761, 1765, 1774, 1919, 1956, 2101, 2118, 2138 (mod 2187)`, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
52 whole ternary progressions only (each 1/2187 of the row
parameter, not lifts of the mod-729 classes, which are excluded):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. Row (2,13) mod 2187 is not
included. -/

namespace CollatzConjecture.UnifiedTernary2187Row12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 25 + 2187z`: buyer `59666194 + 5159780352z`. -/
def route12r25 : Chain :=
  ⟨⟨59666194, 5159780352⟩, 18,
    [⟨⟨55873963, 4831838208⟩, true, 29, 29⟩], 18⟩

theorem row12r25_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59666194 5159780352 :=
  path (face J) hinv route12r25 (by decide +kernel)

/-- Row (2,12), `t = 131 + 2187z`: buyer `309751570 + 5159780352z`. -/
def route12r131 : Chain :=
  ⟨⟨309751570, 5159780352⟩, 18,
    [⟨⟨30592747, 509607936⟩, true, 21, 21⟩,
     ⟨⟨145032283, 2415919104⟩, true, 28, 28⟩], 18⟩

theorem row12r131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309751570 5159780352 :=
  path (face J) hinv route12r131 (by decide +kernel)

/-- Row (2,12), `t = 195 + 2187z`: buyer `460746514 + 5159780352z`. -/
def route12r195 : Chain :=
  ⟨⟨460746514, 5159780352⟩, 18,
    [⟨⟨12798514, 143327232⟩, true, 16, 16⟩,
     ⟨⟨323597035, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨194377483, 2176782336⟩, true, 12, 12⟩,
     ⟨⟨215731387, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨194377492, 2176782336⟩, true, 12, 12⟩,
     ⟨⟨6741595, 75497472⟩, true, 23, 23⟩,
     ⟨⟨102388114, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 460746514 5159780352 :=
  path (face J) hinv route12r195 (by decide +kernel)

/-- Row (2,12), `t = 202 + 2187z`: buyer `477261586 + 5159780352z`. -/
def route12r202 : Chain :=
  ⟨⟨477261586, 5159780352⟩, 18,
    [⟨⟨188547787, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨223464043, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 477261586 5159780352 :=
  path (face J) hinv route12r202 (by decide +kernel)

/-- Row (2,12), `t = 231 + 2187z`: buyer `545681170 + 5159780352z`. -/
def route12r231 : Chain :=
  ⟨⟨545681170, 5159780352⟩, 18,
    [⟨⟨215577739, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨80841691, 764411904⟩, true, 20, 20⟩,
     ⟨⟨127749835, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨121262482, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 545681170 5159780352 :=
  path (face J) hinv route12r231 (by decide +kernel)

/-- Row (2,12), `t = 250 + 2187z`: buyer `590507794 + 5159780352z`. -/
def route12r250 : Chain :=
  ⟨⟨590507794, 5159780352⟩, 18,
    [⟨⟨498240946, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨552976651, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1822555, 15925248⟩, true, 16, 16⟩,
     ⟨⟨103683124, 905969664⟩, false, 25, 25⟩], 18⟩

theorem row12r250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 590507794 5159780352 :=
  path (face J) hinv route12r250 (by decide +kernel)

/-- Row (2,12), `t = 303 + 2187z`: buyer `715550482 + 5159780352z`. -/
def route12r303 : Chain :=
  ⟨⟨715550482, 5159780352⟩, 18,
    [⟨⟨19876402, 143327232⟩, true, 16, 16⟩,
     ⟨⟨59629204, 429981696⟩, false, 16, 16⟩,
     ⟨⟨670071979, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨35335828, 254803968⟩, true, 20, 20⟩,
     ⟨⟨83758996, 603979776⟩, false, 26, 26⟩,
     ⟨⟨159011218, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 715550482 5159780352 :=
  path (face J) hinv route12r303 (by decide +kernel)

/-- Row (2,12), `t = 315 + 2187z`: buyer `743862034 + 5159780352z`. -/
def route12r315 : Chain :=
  ⟨⟨743862034, 5159780352⟩, 18,
    [⟨⟨696584107, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 743862034 5159780352 :=
  path (face J) hinv route12r315 (by decide +kernel)

/-- Row (2,12), `t = 421 + 2187z`: buyer `993947410 + 5159780352z`. -/
def route12r421 : Chain :=
  ⟨⟨993947410, 5159780352⟩, 18,
    [⟨⟨465387355, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 993947410 5159780352 :=
  path (face J) hinv route12r421 (by decide +kernel)

/-- Row (2,12), `t = 507 + 2187z`: buyer `1196846866 + 5159780352z`. -/
def route12r507 : Chain :=
  ⟨⟨1196846866, 5159780352⟩, 18,
    [⟨⟨1063863883, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨820882, 3538944⟩, true, 17, 17⟩,
     ⟨⟨560389204, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1196846866 5159780352 :=
  path (face J) hinv route12r507 (by decide +kernel)

/-- Row (2,12), `t = 586 + 2187z`: buyer `1383231250 + 5159780352z`. -/
def route12r586 : Chain :=
  ⟨⟨1383231250, 5159780352⟩, 18,
    [⟨⟨1167101362, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨182153908, 679477248⟩, true, 23, 23⟩,
     ⟨⟨323829172, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1383231250 5159780352 :=
  path (face J) hinv route12r586 (by decide +kernel)

/-- Row (2,12), `t = 640 + 2187z`: buyer `1510633234 + 5159780352z`. -/
def route12r640 : Chain :=
  ⟨⟨1510633234, 5159780352⟩, 18,
    [⟨⟨795724498, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨66310363, 226492416⟩, false, 23, 23⟩,
     ⟨⟨707310667, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1510633234 5159780352 :=
  path (face J) hinv route12r640 (by decide +kernel)

/-- Row (2,12), `t = 660 + 2187z`: buyer `1557819154 + 5159780352z`. -/
def route12r660 : Chain :=
  ⟨⟨1557819154, 5159780352⟩, 18,
    [⟨⟨1384728139, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3205387, 10616832⟩, true, 17, 17⟩,
     ⟨⟨45587755, 150994944⟩, true, 24, 24⟩,
     ⟨⟨820579636, 2717908992⟩, false, 25, 25⟩], 18⟩

theorem row12r660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1557819154 5159780352 :=
  path (face J) hinv route12r660 (by decide +kernel)

/-- Row (2,12), `t = 690 + 2187z`: buyer `1628598034 + 5159780352z`. -/
def route12r690 : Chain :=
  ⟨⟨1628598034, 5159780352⟩, 18,
    [⟨⟨45238834, 143327232⟩, true, 16, 16⟩,
     ⟨⟨190636075, 603979776⟩, false, 26, 26⟩,
     ⟨⟨361910674, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1628598034 5159780352 :=
  path (face J) hinv route12r690 (by decide +kernel)

/-- Row (2,12), `t = 781 + 2187z`: buyer `1843293970 + 5159780352z`. -/
def route12r781 : Chain :=
  ⟨⟨1843293970, 5159780352⟩, 18,
    [⟨⟨647302132, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨215767378, 603979776⟩, false, 26, 26⟩], 18⟩

theorem row12r781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1843293970 5159780352 :=
  path (face J) hinv route12r781 (by decide +kernel)

/-- Row (2,12), `t = 789 + 2187z`: buyer `1862168338 + 5159780352z`. -/
def route12r789 : Chain :=
  ⟨⟨1862168338, 5159780352⟩, 18,
    [⟨⟨51726898, 143327232⟩, true, 16, 16⟩,
     ⟨⟨108988372, 301989888⟩, true, 25, 25⟩,
     ⟨⟨4310578, 11943936⟩, true, 14, 14⟩,
     ⟨⟨54494155, 150994944⟩, false, 24, 24⟩,
     ⟨⟨413815186, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1862168338 5159780352 :=
  path (face J) hinv route12r789 (by decide +kernel)

/-- Row (2,12), `t = 855 + 2187z`: buyer `2017881874 + 5159780352z`. -/
def route12r855 : Chain :=
  ⟨⟨2017881874, 5159780352⟩, 18,
    [⟨⟨472407643, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1889630578, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2017881874 5159780352 :=
  path (face J) hinv route12r855 (by decide +kernel)

/-- Row (2,12), `t = 924 + 2187z`: buyer `2180673298 + 5159780352z`. -/
def route12r924 : Chain :=
  ⟨⟨2180673298, 5159780352⟩, 18,
    [⟨⟨60574258, 143327232⟩, true, 16, 16⟩,
     ⟨⟨1723001266, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1938376468, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨15953707, 37748736⟩, false, 22, 22⟩,
     ⟨⟨484594066, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2180673298 5159780352 :=
  path (face J) hinv route12r924 (by decide +kernel)

/-- Row (2,12), `t = 960 + 2187z`: buyer `2265607954 + 5159780352z`. -/
def route12r960 : Chain :=
  ⟨⟨2265607954, 5159780352⟩, 18,
    [⟨⟨895054987, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨335645659, 764411904⟩, true, 20, 20⟩,
     ⟨⟨1060806034, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨132600754, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1591209172, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨119475442, 272097792⟩, false, 9, 9⟩,
     ⟨⟨1699206283, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨503468434, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2265607954 5159780352 :=
  path (face J) hinv route12r960 (by decide +kernel)

/-- Row (2,12), `t = 997 + 2187z`: buyer `2352901906 + 5159780352z`. -/
def route12r997 : Chain :=
  ⟨⟨2352901906, 5159780352⟩, 18,
    [⟨⟨464770747, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨550839403, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2352901906 5159780352 :=
  path (face J) hinv route12r997 (by decide +kernel)

/-- Row (2,12), `t = 1000 + 2187z`: buyer `2359979794 + 5159780352z`. -/
def route12r1000 : Chain :=
  ⟨⟨2359979794, 5159780352⟩, 18,
    [⟨⟨552496411, 1207959552⟩, true, 27, 27⟩], 18⟩

theorem row12r1000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2359979794 5159780352 :=
  path (face J) hinv route12r1000 (by decide +kernel)

/-- Row (2,12), `t = 1004 + 2187z`: buyer `2369416978 + 5159780352z`. -/
def route12r1004 : Chain :=
  ⟨⟨2369416978, 5159780352⟩, 18,
    [⟨⟨277352875, 603979776⟩, false, 26, 26⟩,
     ⟨⟨526537099, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨111066418, 241864704⟩, false, 12, 12⟩,
     ⟨⟨156010987, 339738624⟩, false, 22, 22⟩,
     ⟨⟨1579611250, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1872131851, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1109411515, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r1004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2369416978 5159780352 :=
  path (face J) hinv route12r1004 (by decide +kernel)

/-- Row (2,12), `t = 1005 + 2187z`: buyer `2371776274 + 5159780352z`. -/
def route12r1005 : Chain :=
  ⟨⟨2371776274, 5159780352⟩, 18,
    [⟨⟨65882674, 143327232⟩, true, 16, 16⟩,
     ⟨⟨1873996210, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2108245780, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨138814507, 301989888⟩, true, 25, 25⟩,
     ⟨⟨527061394, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2371776274 5159780352 :=
  path (face J) hinv route12r1005 (by decide +kernel)

/-- Row (2,12), `t = 1014 + 2187z`: buyer `2393009938 + 5159780352z`. -/
def route12r1014 : Chain :=
  ⟨⟨2393009938, 5159780352⟩, 18,
    [⟨⟨66472498, 143327232⟩, true, 16, 16⟩,
     ⟨⟨354520027, 764411904⟩, true, 20, 20⟩,
     ⟨⟨2240916715, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨945386740, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨840343771, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨531779986, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2393009938 5159780352 :=
  path (face J) hinv route12r1014 (by decide +kernel)

/-- Row (2,12), `t = 1090 + 2187z`: buyer `2572316434 + 5159780352z`. -/
def route12r1090 : Chain :=
  ⟨⟨2572316434, 5159780352⟩, 18,
    [⟨⟨677482516, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1204413364, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r1090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2572316434 5159780352 :=
  path (face J) hinv route12r1090 (by decide +kernel)

/-- Row (2,12), `t = 1115 + 2187z`: buyer `2631298834 + 5159780352z`. -/
def route12r1115 : Chain :=
  ⟨⟨2631298834, 5159780352⟩, 18,
    [⟨⟨2079050932, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨616015090, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r1115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2631298834 5159780352 :=
  path (face J) hinv route12r1115 (by decide +kernel)

/-- Row (2,12), `t = 1117 + 2187z`: buyer `2636017426 + 5159780352z`. -/
def route12r1117 : Chain :=
  ⟨⟨2636017426, 5159780352⟩, 18,
    [⟨⟨1251078580, 2448880128⟩, false, 9, 9⟩,
     ⟨⟨1851359284, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2468479051, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2636017426 5159780352 :=
  path (face J) hinv route12r1117 (by decide +kernel)

/-- Row (2,12), `t = 1203 + 2187z`: buyer `2838916882 + 5159780352z`. -/
def route12r1203 : Chain :=
  ⟨⟨2838916882, 5159780352⟩, 18,
    [⟨⟨1121547403, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨664620715, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨420580171, 764411904⟩, false, 20, 20⟩,
     ⟨⟨2772379, 5038848⟩, true, 8, 8⟩,
     ⟨⟨630870418, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2838916882 5159780352 :=
  path (face J) hinv route12r1203 (by decide +kernel)

/-- Row (2,12), `t = 1223 + 2187z`: buyer `2886102802 + 5159780352z`. -/
def route12r1223 : Chain :=
  ⟨⟨2886102802, 5159780352⟩, 18,
    [⟨⟨760125835, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨641356210, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨47507851, 84934656⟩, false, 20, 20⟩,
     ⟨⟨1351334827, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r1223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2886102802 5159780352 :=
  path (face J) hinv route12r1223 (by decide +kernel)

/-- Row (2,12), `t = 1282 + 2187z`: buyer `3025301266 + 5159780352z`. -/
def route12r1282 : Chain :=
  ⟨⟨3025301266, 5159780352⟩, 18,
    [⟨⟨298795186, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1416510514, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r1282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3025301266 5159780352 :=
  path (face J) hinv route12r1282 (by decide +kernel)

/-- Row (2,12), `t = 1297 + 2187z`: buyer `3060690706 + 5159780352z`. -/
def route12r1297 : Chain :=
  ⟨⟨3060690706, 5159780352⟩, 18,
    [⟨⟨1433080603, 2415919104⟩, true, 28, 28⟩], 18⟩

theorem row12r1297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3060690706 5159780352 :=
  path (face J) hinv route12r1297 (by decide +kernel)

/-- Row (2,12), `t = 1336 + 2187z`: buyer `3152703250 + 5159780352z`. -/
def route12r1336 : Chain :=
  ⟨⟨3152703250, 5159780352⟩, 18,
    [⟨⟨103792699, 169869312⟩, true, 21, 21⟩,
     ⟨⟨2952325675, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3152703250 5159780352 :=
  path (face J) hinv route12r1336 (by decide +kernel)

/-- Row (2,12), `t = 1342 + 2187z`: buyer `3166859026 + 5159780352z`. -/
def route12r1342 : Chain :=
  ⟨⟨3166859026, 5159780352⟩, 18,
    [⟨⟨556046578, 905969664⟩, true, 25, 25⟩,
     ⟨⟨2965581748, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3166859026 5159780352 :=
  path (face J) hinv route12r1342 (by decide +kernel)

/-- Row (2,12), `t = 1373 + 2187z`: buyer `3239997202 + 5159780352z`. -/
def route12r1373 : Chain :=
  ⟨⟨3239997202, 5159780352⟩, 18,
    [⟨⟨3034071451, 4831838208⟩, true, 29, 29⟩], 18⟩

theorem row12r1373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3239997202 5159780352 :=
  path (face J) hinv route12r1373 (by decide +kernel)

/-- Row (2,12), `t = 1419 + 2187z`: buyer `3348524818 + 5159780352z`. -/
def route12r1419 : Chain :=
  ⟨⟨3348524818, 5159780352⟩, 18,
    [⟨⟨3135701332, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨82679572, 127401984⟩, false, 19, 19⟩,
     ⟨⟨24497659, 37748736⟩, true, 22, 22⟩,
     ⟨⟨744116626, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3348524818 5159780352 :=
  path (face J) hinv route12r1419 (by decide +kernel)

/-- Row (2,12), `t = 1518 + 2187z`: buyer `3582095122 + 5159780352z`. -/
def route12r1518 : Chain :=
  ⟨⟨3582095122, 5159780352⟩, 18,
    [⟨⟨3354426523, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3582095122 5159780352 :=
  path (face J) hinv route12r1518 (by decide +kernel)

/-- Row (2,12), `t = 1528 + 2187z`: buyer `3605688082 + 5159780352z`. -/
def route12r1528 : Chain :=
  ⟨⟨3605688082, 5159780352⟩, 18,
    [⟨⟨118705780, 169869312⟩, true, 21, 21⟩,
     ⟨⟨1688259988, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r1528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3605688082 5159780352 :=
  path (face J) hinv route12r1528 (by decide +kernel)

/-- Row (2,12), `t = 1550 + 2187z`: buyer `3657592594 + 5159780352z`. -/
def route12r1550 : Chain :=
  ⟨⟨3657592594, 5159780352⟩, 18,
    [⟨⟨214070347, 301989888⟩, true, 25, 25⟩,
     ⟨⟨160552747, 226492416⟩, false, 23, 23⟩,
     ⟨⟨642210994, 905969664⟩, true, 25, 25⟩,
     ⟨⟨856281394, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2568844180, 3623878656⟩, false, 27, 27⟩], 18⟩

theorem row12r1550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3657592594 5159780352 :=
  path (face J) hinv route12r1550 (by decide +kernel)

/-- Row (2,12), `t = 1555 + 2187z`: buyer `3669389074 + 5159780352z`. -/
def route12r1555 : Chain :=
  ⟨⟨3669389074, 5159780352⟩, 18,
    [⟨⟨2174452786, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨724817611, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨2899270450, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨644282299, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3436172299, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3669389074 5159780352 :=
  path (face J) hinv route12r1555 (by decide +kernel)

/-- Row (2,12), `t = 1587 + 2187z`: buyer `3744886546 + 5159780352z`. -/
def route12r1587 : Chain :=
  ⟨⟨3744886546, 5159780352⟩, 18,
    [⟨⟨1753435675, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r1587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3744886546 5159780352 :=
  path (face J) hinv route12r1587 (by decide +kernel)

/-- Row (2,12), `t = 1653 + 2187z`: buyer `3900600082 + 5159780352z`. -/
def route12r1653 : Chain :=
  ⟨⟨3900600082, 5159780352⟩, 18,
    [⟨⟨108350002, 143327232⟩, true, 16, 16⟩,
     ⟨⟨3081955762, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3467200276, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2257291, 2985984⟩, false, 12, 12⟩,
     ⟨⟨228292939, 301989888⟩, true, 25, 25⟩,
     ⟨⟨866800018, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3900600082 5159780352 :=
  path (face J) hinv route12r1653 (by decide +kernel)

/-- Row (2,12), `t = 1689 + 2187z`: buyer `3985534738 + 5159780352z`. -/
def route12r1689 : Chain :=
  ⟨⟨3985534738, 5159780352⟩, 18,
    [⟨⟨1574532235, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨332127892, 429981696⟩, false, 16, 16⟩,
     ⟨⟨236446516, 306110016⟩, false, 6, 6⟩,
     ⟨⟨1180899163, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1399584178, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨116632018, 150994944⟩, false, 24, 24⟩,
     ⟨⟨885674386, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3985534738 5159780352 :=
  path (face J) hinv route12r1689 (by decide +kernel)

/-- Row (2,12), `t = 1734 + 2187z`: buyer `4091703058 + 5159780352z`. -/
def route12r1734 : Chain :=
  ⟨⟨4091703058, 5159780352⟩, 18,
    [⟨⟨113658418, 143327232⟩, true, 16, 16⟩,
     ⟨⟨340975252, 429981696⟩, false, 16, 16⟩,
     ⟨⟨957911284, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1915822738, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2045851723, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨239477842, 301989888⟩, true, 25, 25⟩,
     ⟨⟨215773426, 272097792⟩, false, 9, 9⟩,
     ⟨⟨3068777611, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨909267346, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4091703058 5159780352 :=
  path (face J) hinv route12r1734 (by decide +kernel)

/-- Row (2,12), `t = 1743 + 2187z`: buyer `4112936722 + 5159780352z`. -/
def route12r1743 : Chain :=
  ⟨⟨4112936722, 5159780352⟩, 18,
    [⟨⟨114248242, 143327232⟩, true, 16, 16⟩,
     ⟨⟨609323995, 764411904⟩, true, 20, 20⟩,
     ⟨⟨60180148, 75497472⟩, true, 23, 23⟩,
     ⟨⟨240720562, 301989888⟩, false, 25, 25⟩,
     ⟨⟨913985938, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4112936722 5159780352 :=
  path (face J) hinv route12r1743 (by decide +kernel)

/-- Row (2,12), `t = 1761 + 2187z`: buyer `4155404050 + 5159780352z`. -/
def route12r1761 : Chain :=
  ⟨⟨4155404050, 5159780352⟩, 18,
    [⟨⟨115427890, 143327232⟩, true, 16, 16⟩,
     ⟨⟨3891297547, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨364809115, 452984832⟩, false, 24, 24⟩,
     ⟨⟨923423122, 1146617856⟩, false, 19, 19⟩], 18⟩

theorem row12r1761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4155404050 5159780352 :=
  path (face J) hinv route12r1761 (by decide +kernel)

/-- Row (2,12), `t = 1765 + 2187z`: buyer `4164841234 + 5159780352z`. -/
def route12r1765 : Chain :=
  ⟨⟨4164841234, 5159780352⟩, 18,
    [⟨⟨2193825835, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1950067531, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨487516852, 603979776⟩, false, 26, 26⟩], 18⟩

theorem row12r1765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4164841234 5159780352 :=
  path (face J) hinv route12r1765 (by decide +kernel)

/-- Row (2,12), `t = 1774 + 2187z`: buyer `4186074898 + 5159780352z`. -/
def route12r1774 : Chain :=
  ⟨⟨4186074898, 5159780352⟩, 18,
    [⟨⟨3920018923, 4831838208⟩, true, 29, 29⟩], 18⟩

theorem row12r1774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4186074898 5159780352 :=
  path (face J) hinv route12r1774 (by decide +kernel)

/-- Row (2,12), `t = 1919 + 2187z`: buyer `4528172818 + 5159780352z`. -/
def route12r1919 : Chain :=
  ⟨⟨4528172818, 5159780352⟩, 18,
    [⟨⟨4240373995, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r1919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4528172818 5159780352 :=
  path (face J) hinv route12r1919 (by decide +kernel)

/-- Row (2,12), `t = 1956 + 2187z`: buyer `4615466770 + 5159780352z`. -/
def route12r1956 : Chain :=
  ⟨⟨4615466770, 5159780352⟩, 18,
    [⟨⟨4102637131, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4322119771, 4831838208⟩, true, 29, 29⟩], 18⟩

theorem row12r1956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4615466770 5159780352 :=
  path (face J) hinv route12r1956 (by decide +kernel)

/-- Row (2,12), `t = 2101 + 2187z`: buyer `4957564690 + 5159780352z`. -/
def route12r2101 : Chain :=
  ⟨⟨4957564690, 5159780352⟩, 18,
    [⟨⟨4642474843, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r2101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4957564690 5159780352 :=
  path (face J) hinv route12r2101 (by decide +kernel)

/-- Row (2,12), `t = 2118 + 2187z`: buyer `4997672722 + 5159780352z`. -/
def route12r2118 : Chain :=
  ⟨⟨4997672722, 5159780352⟩, 18,
    [⟨⟨4442375755, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨292502107, 301989888⟩, true, 25, 25⟩,
     ⟨⟨740395963, 764411904⟩, false, 20, 20⟩,
     ⟨⟨1755012628, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2632518964, 2717908992⟩, false, 25, 25⟩], 18⟩

theorem row12r2118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4997672722 5159780352 :=
  path (face J) hinv route12r2118 (by decide +kernel)

/-- Row (2,12), `t = 2138 + 2187z`: buyer `5044858642 + 5159780352z`. -/
def route12r2138 : Chain :=
  ⟨⟨5044858642, 5159780352⟩, 18,
    [⟨⟨3543165460, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨124564411, 127401984⟩, false, 19, 19⟩,
     ⟨⟨4724220619, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r2138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5044858642 5159780352 :=
  path (face J) hinv route12r2138 (by decide +kernel)

end CollatzConjecture.UnifiedTernary2187Row12
