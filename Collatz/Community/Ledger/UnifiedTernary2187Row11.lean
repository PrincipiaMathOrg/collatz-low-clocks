import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-2187 lines on row (2,11): 76 new classes

Formalizes the 76 new exact face-price Bottom-helper paths of
n-9b17a46d88 on row (2,11) at `t = 17, 25, 53, 60, 64, 79, 134, 142, 187, 188, 206, 215, 250, 287, 404, 425, 449, 469, 558, 617, 632, 690, 701, 777, 782, 793, 827, 863, 901, 907, 915, 917, 922, 989, 1008, 1052, 1081, 1087, 1106, 1141, 1178, 1187, 1275, 1299, 1313, 1446, 1471, 1498, 1511, 1522, 1556, 1579, 1582, 1591, 1592, 1646, 1653, 1662, 1718, 1724, 1745, 1761, 1835, 1862, 1881, 1907, 1916, 1936, 1963, 1997, 2017, 2067, 2081, 2108, 2121, 2159 (mod 2187)`, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
76 whole ternary progressions only (each 1/2187 of the row
parameter, not lifts of the mod-729 classes, which are excluded):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. Row (2,12) mod 2187 is not
included. -/

namespace CollatzConjecture.UnifiedTernary2187Row11
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,11), `t = 17 + 2187z`: buyer `20147986 + 2579890176z`. -/
def route11r17 : Chain :=
  ⟨⟨20147986, 2579890176⟩, 17,
    [⟨⟨1678996, 214990848⟩, true, 15, 15⟩,
     ⟨⟨18867412, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4716820, 603979776⟩, false, 26, 26⟩,
     ⟨⟨3979819, 509607936⟩, true, 21, 21⟩,
     ⟨⟨4477330, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r17_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20147986 2579890176 :=
  path (face J) hinv route11r17 (by decide +kernel)

/-- Row (2,11), `t = 25 + 2187z`: buyer `29585170 + 2579890176z`. -/
def route11r25 : Chain :=
  ⟨⟨29585170, 2579890176⟩, 17,
    [⟨⟨20778571, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1731547, 150994944⟩, false, 24, 24⟩,
     ⟨⟨15583915, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨8765947, 764411904⟩, false, 20, 20⟩,
     ⟨⟨10389259, 905969664⟩, false, 25, 25⟩,
     ⟨⟨6926203, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r25_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29585170 2579890176 :=
  path (face J) hinv route11r25 (by decide +kernel)

/-- Row (2,11), `t = 53 + 2187z`: buyer `62615314 + 2579890176z`. -/
def route11r53 : Chain :=
  ⟨⟨62615314, 2579890176⟩, 17,
    [⟨⟨5217940, 214990848⟩, true, 15, 15⟩,
     ⟨⟨10435915, 429981696⟩, false, 16, 16⟩,
     ⟨⟨29317906, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨55658260, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1832338, 75497472⟩, false, 23, 23⟩,
     ⟨⟨61147, 2519424⟩, true, 7, 7⟩,
     ⟨⟨13914514, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r53_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62615314 2579890176 :=
  path (face J) hinv route11r53 (by decide +kernel)

/-- Row (2,11), `t = 60 + 2187z`: buyer `70872850 + 2579890176z`. -/
def route11r60 : Chain :=
  ⟨⟨70872850, 2579890176⟩, 17,
    [⟨⟨4148020, 150994944⟩, true, 24, 24⟩,
     ⟨⟨66367252, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨6222043, 226492416⟩, true, 23, 23⟩,
     ⟨⟨18666100, 679477248⟩, false, 23, 23⟩], 17⟩

theorem row11r60_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70872850 2579890176 :=
  path (face J) hinv route11r60 (by decide +kernel)

/-- Row (2,11), `t = 64 + 2187z`: buyer `75591442 + 2579890176z`. -/
def route11r64 : Chain :=
  ⟨⟨75591442, 2579890176⟩, 17,
    [⟨⟨13272562, 452984832⟩, true, 24, 24⟩,
     ⟨⟨699922, 23887872⟩, true, 15, 15⟩,
     ⟨⟨4424203, 150994944⟩, false, 24, 24⟩,
     ⟨⟨29862676, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨53089300, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨13272571, 452984832⟩, false, 24, 24⟩], 17⟩

theorem row11r64_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75591442 2579890176 :=
  path (face J) hinv route11r64 (by decide +kernel)

/-- Row (2,11), `t = 79 + 2187z`: buyer `93286162 + 2579890176z`. -/
def route11r79 : Chain :=
  ⟨⟨93286162, 2579890176⟩, 17,
    [⟨⟨78710194, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨12284596, 339738624⟩, true, 22, 22⟩,
     ⟨⟨21839284, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r79_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93286162 2579890176 :=
  path (face J) hinv route11r79 (by decide +kernel)

/-- Row (2,11), `t = 134 + 2187z`: buyer `158166802 + 2579890176z`. -/
def route11r134 : Chain :=
  ⟨⟨158166802, 2579890176⟩, 17,
    [⟨⟨13180564, 214990848⟩, true, 15, 15⟩,
     ⟨⟨111085588, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨7414066, 120932352⟩, false, 11, 11⟩,
     ⟨⟨140592628, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨124971220, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨55542484, 905969664⟩, false, 25, 25⟩,
     ⟨⟨4628539, 75497472⟩, true, 23, 23⟩,
     ⟨⟨35148178, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158166802 2579890176 :=
  path (face J) hinv route11r134 (by decide +kernel)

/-- Row (2,11), `t = 142 + 2187z`: buyer `167603986 + 2579890176z`. -/
def route11r142 : Chain :=
  ⟨⟨167603986, 2579890176⟩, 17,
    [⟨⟨88285204, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨19618939, 301989888⟩, false, 25, 25⟩], 17⟩

theorem row11r142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167603986 2579890176 :=
  path (face J) hinv route11r142 (by decide +kernel)

/-- Row (2,11), `t = 187 + 2187z`: buyer `220688146 + 2579890176z`. -/
def route11r187 : Chain :=
  ⟨⟨220688146, 2579890176⟩, 17,
    [⟨⟨77498155, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1816363, 21233664⟩, true, 18, 18⟩,
     ⟨⟨103330891, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220688146 2579890176 :=
  path (face J) hinv route11r187 (by decide +kernel)

/-- Row (2,11), `t = 188 + 2187z`: buyer `221867794 + 2579890176z`. -/
def route11r188 : Chain :=
  ⟨⟨221867794, 2579890176⟩, 17,
    [⟨⟨18488980, 214990848⟩, true, 15, 15⟩,
     ⟨⟨175302964, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨51941620, 603979776⟩, true, 26, 26⟩,
     ⟨⟨103883410, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨110934091, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨12985426, 150994944⟩, true, 24, 24⟩,
     ⟨⟨11700082, 136048896⟩, false, 8, 8⟩,
     ⟨⟨166401163, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨49303954, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221867794 2579890176 :=
  path (face J) hinv route11r188 (by decide +kernel)

/-- Row (2,11), `t = 206 + 2187z`: buyer `243101458 + 2579890176z`. -/
def route11r206 : Chain :=
  ⟨⟨243101458, 2579890176⟩, 17,
    [⟨⟨20258452, 214990848⟩, true, 15, 15⟩,
     ⟨⟨227650699, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨216090388, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨14228146, 150994944⟩, false, 24, 24⟩,
     ⟨⟨54022546, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243101458 2579890176 :=
  path (face J) hinv route11r206 (by decide +kernel)

/-- Row (2,11), `t = 215 + 2187z`: buyer `253718290 + 2579890176z`. -/
def route11r215 : Chain :=
  ⟨⟨253718290, 2579890176⟩, 17,
    [⟨⟨21143188, 214990848⟩, true, 15, 15⟩,
     ⟨⟨29699092, 301989888⟩, true, 25, 25⟩,
     ⟨⟨178194196, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨33411403, 339738624⟩, false, 22, 22⟩,
     ⟨⟨56381842, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253718290 2579890176 :=
  path (face J) hinv route11r215 (by decide +kernel)

/-- Row (2,11), `t = 250 + 2187z`: buyer `295005970 + 2579890176z`. -/
def route11r250 : Chain :=
  ⟨⟨295005970, 2579890176⟩, 17,
    [⟨⟨155394091, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨138128203, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨34532020, 301989888⟩, false, 25, 25⟩], 17⟩

theorem row11r250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 295005970 2579890176 :=
  path (face J) hinv route11r250 (by decide +kernel)

/-- Row (2,11), `t = 287 + 2187z`: buyer `338652946 + 2579890176z`. -/
def route11r287 : Chain :=
  ⟨⟨338652946, 2579890176⟩, 17,
    [⟨⟨28221076, 214990848⟩, true, 15, 15⟩,
     ⟨⟨39641131, 301989888⟩, false, 25, 25⟩,
     ⟨⟨75256210, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338652946 2579890176 :=
  path (face J) hinv route11r287 (by decide +kernel)

/-- Row (2,11), `t = 404 + 2187z`: buyer `476671762 + 2579890176z`. -/
def route11r404 : Chain :=
  ⟨⟨476671762, 2579890176⟩, 17,
    [⟨⟨39722644, 214990848⟩, true, 15, 15⟩,
     ⟨⟨83695474, 452984832⟩, true, 24, 24⟩,
     ⟨⟨423708436, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨446375467, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3923218, 21233664⟩, false, 18, 18⟩,
     ⟨⟨465499, 2519424⟩, true, 7, 7⟩,
     ⟨⟨105927058, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 476671762 2579890176 :=
  path (face J) hinv route11r404 (by decide +kernel)

/-- Row (2,11), `t = 425 + 2187z`: buyer `501444370 + 2579890176z`. -/
def route11r425 : Chain :=
  ⟨⟨501444370, 2579890176⟩, 17,
    [⟨⟨222864148, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨469573876, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 501444370 2579890176 :=
  path (face J) hinv route11r425 (by decide +kernel)

/-- Row (2,11), `t = 449 + 2187z`: buyer `529755922 + 2579890176z`. -/
def route11r449 : Chain :=
  ⟨⟨529755922, 2579890176⟩, 17,
    [⟨⟨44146324, 214990848⟩, true, 15, 15⟩,
     ⟨⟨248043124, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨132439051, 644972544⟩, true, 15, 15⟩,
     ⟨⟨117723538, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 529755922 2579890176 :=
  path (face J) hinv route11r449 (by decide +kernel)

/-- Row (2,11), `t = 469 + 2187z`: buyer `553348882 + 2579890176z`. -/
def route11r469 : Chain :=
  ⟨⟨553348882, 2579890176⟩, 17,
    [⟨⟨466888114, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨72868987, 339738624⟩, true, 22, 22⟩,
     ⟨⟨291475954, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨194317300, 905969664⟩, true, 25, 25⟩,
     ⟨⟨64772434, 301989888⟩, false, 25, 25⟩], 17⟩

theorem row11r469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 553348882 2579890176 :=
  path (face J) hinv route11r469 (by decide +kernel)

/-- Row (2,11), `t = 558 + 2187z`: buyer `658337554 + 2579890176z`. -/
def route11r558 : Chain :=
  ⟨⟨658337554, 2579890176⟩, 17,
    [⟨⟨616495339, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 658337554 2579890176 :=
  path (face J) hinv route11r558 (by decide +kernel)

/-- Row (2,11), `t = 617 + 2187z`: buyer `727936786 + 2579890176z`. -/
def route11r617 : Chain :=
  ⟨⟨727936786, 2579890176⟩, 17,
    [⟨⟨60661396, 214990848⟩, true, 15, 15⟩,
     ⟨⟨1997083, 7077888⟩, true, 18, 18⟩,
     ⟨⟨17973748, 63700992⟩, false, 18, 18⟩,
     ⟨⟨681671026, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 727936786 2579890176 :=
  path (face J) hinv route11r617 (by decide +kernel)

/-- Row (2,11), `t = 632 + 2187z`: buyer `745631506 + 2579890176z`. -/
def route11r632 : Chain :=
  ⟨⟨745631506, 2579890176⟩, 17,
    [⟨⟨662783563, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨698241115, 2415919104⟩, true, 28, 28⟩], 17⟩

theorem row11r632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 745631506 2579890176 :=
  path (face J) hinv route11r632 (by decide +kernel)

/-- Row (2,11), `t = 690 + 2187z`: buyer `814051090 + 2579890176z`. -/
def route11r690 : Chain :=
  ⟨⟨814051090, 2579890176⟩, 17,
    [⟨⟨428800555, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨190578034, 603979776⟩, false, 26, 26⟩,
     ⟨⟨47644507, 150994944⟩, false, 24, 24⟩,
     ⟨⟨643200859, 2038431744⟩, true, 23, 23⟩], 17⟩

theorem row11r690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 814051090 2579890176 :=
  path (face J) hinv route11r690 (by decide +kernel)

/-- Row (2,11), `t = 701 + 2187z`: buyer `827027218 + 2579890176z`. -/
def route11r701 : Chain :=
  ⟨⟨827027218, 2579890176⟩, 17,
    [⟨⟨774463474, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨38766898, 120932352⟩, false, 11, 11⟩,
     ⟨⟨48403963, 150994944⟩, false, 24, 24⟩,
     ⟨⟨435635668, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨3025243, 9437184⟩, true, 20, 20⟩,
     ⟨⟨183783826, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 827027218 2579890176 :=
  path (face J) hinv route11r701 (by decide +kernel)

/-- Row (2,11), `t = 777 + 2187z`: buyer `916680466 + 2579890176z`. -/
def route11r777 : Chain :=
  ⟨⟨916680466, 2579890176⟩, 17,
    [⟨⟨90536338, 254803968⟩, true, 20, 20⟩,
     ⟨⟨160953490, 452984832⟩, false, 24, 24⟩,
     ⟨⟨11317042, 31850496⟩, true, 17, 17⟩,
     ⟨⟨30178738, 84934656⟩, true, 20, 20⟩,
     ⟨⟨858418651, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 916680466 2579890176 :=
  path (face J) hinv route11r777 (by decide +kernel)

/-- Row (2,11), `t = 782 + 2187z`: buyer `922578706 + 2579890176z`. -/
def route11r782 : Chain :=
  ⟨⟨922578706, 2579890176⟩, 17,
    [⟨⟨107992747, 301989888⟩, true, 25, 25⟩,
     ⟨⟨863942059, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨43245874, 120932352⟩, false, 11, 11⟩,
     ⟨⟨820069876, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨728950996, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨15186475, 42467328⟩, false, 19, 19⟩,
     ⟨⟨364475467, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨205017490, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 922578706 2579890176 :=
  path (face J) hinv route11r782 (by decide +kernel)

/-- Row (2,11), `t = 793 + 2187z`: buyer `935554834 + 2579890176z`. -/
def route11r793 : Chain :=
  ⟨⟨935554834, 2579890176⟩, 17,
    [⟨⟨164267506, 452984832⟩, true, 24, 24⟩,
     ⟨⟨109511668, 301989888⟩, false, 25, 25⟩,
     ⟨⟨41066875, 113246208⟩, false, 22, 22⟩,
     ⟨⟨277201396, 764411904⟩, false, 20, 20⟩,
     ⟨⟨54755803, 150994944⟩, true, 24, 24⟩,
     ⟨⟨164267515, 452984832⟩, false, 24, 24⟩], 17⟩

theorem row11r793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 935554834 2579890176 :=
  path (face J) hinv route11r793 (by decide +kernel)

/-- Row (2,11), `t = 827 + 2187z`: buyer `975662866 + 2579890176z`. -/
def route11r827 : Chain :=
  ⟨⟨975662866, 2579890176⟩, 17,
    [⟨⟨456826123, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨913652299, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨45734194, 120932352⟩, false, 11, 11⟩,
     ⟨⟨342619570, 905969664⟩, true, 25, 25⟩,
     ⟨⟨6022603, 15925248⟩, true, 16, 16⟩,
     ⟨⟨216813970, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 975662866 2579890176 :=
  path (face J) hinv route11r827 (by decide +kernel)

/-- Row (2,11), `t = 863 + 2187z`: buyer `1018130194 + 2579890176z`. -/
def route11r863 : Chain :=
  ⟨⟨1018130194, 2579890176⟩, 17,
    [⟨⟨84844180, 214990848⟩, true, 15, 15⟩,
     ⟨⟨715065364, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨238355092, 603979776⟩, false, 26, 26⟩,
     ⟨⟨33518683, 84934656⟩, true, 20, 20⟩,
     ⟨⟨134074738, 339738624⟩, true, 22, 22⟩,
     ⟨⟨226251154, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1018130194 2579890176 :=
  path (face J) hinv route11r863 (by decide +kernel)

/-- Row (2,11), `t = 901 + 2187z`: buyer `1062956818 + 2579890176z`. -/
def route11r901 : Chain :=
  ⟨⟨1062956818, 2579890176⟩, 17,
    [⟨⟨209966779, 509607936⟩, true, 21, 21⟩,
     ⟨⟨248849515, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1062956818 2579890176 :=
  path (face J) hinv route11r901 (by decide +kernel)

/-- Row (2,11), `t = 907 + 2187z`: buyer `1070034706 + 2579890176z`. -/
def route11r907 : Chain :=
  ⟨⟨1070034706, 2579890176⟩, 17,
    [⟨⟨845459515, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨250506523, 603979776⟩, true, 26, 26⟩], 17⟩

theorem row11r907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1070034706 2579890176 :=
  path (face J) hinv route11r907 (by decide +kernel)

/-- Row (2,11), `t = 915 + 2187z`: buyer `1079471890 + 2579890176z`. -/
def route11r915 : Chain :=
  ⟨⟨1079471890, 2579890176⟩, 17,
    [⟨⟨284305339, 679477248⟩, true, 23, 23⟩,
     ⟨⟨319843531, 764411904⟩, true, 20, 20⟩,
     ⟨⟨71076340, 169869312⟩, true, 21, 21⟩,
     ⟨⟨639687124, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨85387924, 204073344⟩, true, 7, 7⟩,
     ⟨⟨26653627, 63700992⟩, false, 18, 18⟩,
     ⟨⟨505431739, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1079471890 2579890176 :=
  path (face J) hinv route11r915 (by decide +kernel)

/-- Row (2,11), `t = 917 + 2187z`: buyer `1081831186 + 2579890176z`. -/
def route11r917 : Chain :=
  ⟨⟨1081831186, 2579890176⟩, 17,
    [⟨⟨90152596, 214990848⟩, true, 15, 15⟩,
     ⟨⟨854780338, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨961627924, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨63317035, 150994944⟩, true, 24, 24⟩,
     ⟨⟨240406930, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1081831186 2579890176 :=
  path (face J) hinv route11r917 (by decide +kernel)

/-- Row (2,11), `t = 922 + 2187z`: buyer `1087729426 + 2579890176z`. -/
def route11r922 : Chain :=
  ⟨⟨1087729426, 2579890176⟩, 17,
    [⟨⟨1018596187, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1087729426 2579890176 :=
  path (face J) hinv route11r922 (by decide +kernel)

/-- Row (2,11), `t = 989 + 2187z`: buyer `1166765842 + 2579890176z`. -/
def route11r989 : Chain :=
  ⟨⟨1166765842, 2579890176⟩, 17,
    [⟨⟨97230484, 214990848⟩, true, 15, 15⟩,
     ⟨⟨136576171, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1037125396, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨7202251, 15925248⟩, true, 16, 16⟩,
     ⟨⟨259281298, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1166765842 2579890176 :=
  path (face J) hinv route11r989 (by decide +kernel)

/-- Row (2,11), `t = 1008 + 2187z`: buyer `1189179154 + 2579890176z`. -/
def route11r1008 : Chain :=
  ⟨⟨1189179154, 2579890176⟩, 17,
    [⟨⟨352349362, 764411904⟩, true, 20, 20⟩,
     ⟨⟨55742770, 120932352⟩, false, 11, 11⟩,
     ⟨⟨556798987, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨9787483, 21233664⟩, true, 18, 18⟩,
     ⟨⟨1113598036, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1189179154 2579890176 :=
  path (face J) hinv route11r1008 (by decide +kernel)

/-- Row (2,11), `t = 1052 + 2187z`: buyer `1241083666 + 2579890176z`. -/
def route11r1052 : Chain :=
  ⟨⟨1241083666, 2579890176⟩, 17,
    [⟨⟨290550907, 603979776⟩, true, 26, 26⟩,
     ⟨⟨275796370, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1241083666 2579890176 :=
  path (face J) hinv route11r1052 (by decide +kernel)

/-- Row (2,11), `t = 1081 + 2187z`: buyer `1275293458 + 2579890176z`. -/
def route11r1081 : Chain :=
  ⟨⟨1275293458, 2579890176⟩, 17,
    [⟨⟨1076028850, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨597119563, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨83969938, 169869312⟩, false, 21, 21⟩,
     ⟨⟨377864722, 764411904⟩, true, 20, 20⟩,
     ⟨⟨671759515, 1358954496⟩, true, 24, 24⟩], 17⟩

theorem row11r1081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1275293458 2579890176 :=
  path (face J) hinv route11r1081 (by decide +kernel)

/-- Row (2,11), `t = 1087 + 2187z`: buyer `1282371346 + 2579890176z`. -/
def route11r1087 : Chain :=
  ⟨⟨1282371346, 2579890176⟩, 17,
    [⟨⟨337743883, 679477248⟩, true, 23, 23⟩,
     ⟨⟨28145323, 56623104⟩, false, 21, 21⟩,
     ⟨⟨360666955, 725594112⟩, false, 12, 12⟩,
     ⟨⟨506615860, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨600433588, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r1087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1282371346 2579890176 :=
  path (face J) hinv route11r1087 (by decide +kernel)

/-- Row (2,11), `t = 1106 + 2187z`: buyer `1304784658 + 2579890176z`. -/
def route11r1106 : Chain :=
  ⟨⟨1304784658, 2579890176⟩, 17,
    [⟨⟨305463988, 603979776⟩, true, 26, 26⟩,
     ⟨⟨229098043, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1221856219, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨289952146, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1304784658 2579890176 :=
  path (face J) hinv route11r1106 (by decide +kernel)

/-- Row (2,11), `t = 1141 + 2187z`: buyer `1346072338 + 2579890176z`. -/
def route11r1141 : Chain :=
  ⟨⟨1346072338, 2579890176⟩, 17,
    [⟨⟨630259732, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1260519499, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1346072338 2579890176 :=
  path (face J) hinv route11r1141 (by decide +kernel)

/-- Row (2,11), `t = 1178 + 2187z`: buyer `1389719314 + 2579890176z`. -/
def route11r1178 : Chain :=
  ⟨⟨1389719314, 2579890176⟩, 17,
    [⟨⟨115809940, 214990848⟩, true, 15, 15⟩,
     ⟨⟨650696212, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨366016267, 679477248⟩, true, 23, 23⟩,
     ⟨⟨325347796, 603979776⟩, true, 26, 26⟩,
     ⟨⟨308826514, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1389719314 2579890176 :=
  path (face J) hinv route11r1178 (by decide +kernel)

/-- Row (2,11), `t = 1187 + 2187z`: buyer `1400336146 + 2579890176z`. -/
def route11r1187 : Chain :=
  ⟨⟨1400336146, 2579890176⟩, 17,
    [⟨⟨655667218, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨311185810, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1400336146 2579890176 :=
  path (face J) hinv route11r1187 (by decide +kernel)

/-- Row (2,11), `t = 1275 + 2187z`: buyer `1504145170 + 2579890176z`. -/
def route11r1275 : Chain :=
  ⟨⟨1504145170, 2579890176⟩, 17,
    [⟨⟨1408545586, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨396153460, 679477248⟩, false, 23, 23⟩], 17⟩

theorem row11r1275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1504145170 2579890176 :=
  path (face J) hinv route11r1275 (by decide +kernel)

/-- Row (2,11), `t = 1299 + 2187z`: buyer `1532456722 + 2579890176z`. -/
def route11r1299 : Chain :=
  ⟨⟨1532456722, 2579890176⟩, 17,
    [⟨⟨358764436, 603979776⟩, true, 26, 26⟩,
     ⟨⟨33634162, 56623104⟩, false, 21, 21⟩,
     ⟨⟨717528619, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨538146667, 905969664⟩, false, 25, 25⟩], 17⟩

theorem row11r1299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1532456722 2579890176 :=
  path (face J) hinv route11r1299 (by decide +kernel)

/-- Row (2,11), `t = 1313 + 2187z`: buyer `1548971794 + 2579890176z`. -/
def route11r1313 : Chain :=
  ⟨⟨1548971794, 2579890176⟩, 17,
    [⟨⟨129080980, 214990848⟩, true, 15, 15⟩,
     ⟨⟨871296724, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨362630836, 603979776⟩, true, 26, 26⟩,
     ⟨⟨9561556, 15925248⟩, true, 16, 16⟩,
     ⟨⟨50994964, 84934656⟩, false, 20, 20⟩,
     ⟨⟨9561547, 15925248⟩, true, 16, 16⟩,
     ⟨⟨344215954, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1548971794 2579890176 :=
  path (face J) hinv route11r1313 (by decide +kernel)

/-- Row (2,11), `t = 1446 + 2187z`: buyer `1705864978 + 2579890176z`. -/
def route11r1446 : Chain :=
  ⟨⟨1705864978, 2579890176⟩, 17,
    [⟨⟨84240244, 127401984⟩, true, 19, 19⟩,
     ⟨⟨49920139, 75497472⟩, true, 23, 23⟩,
     ⟨⟨28080082, 42467328⟩, true, 19, 19⟩,
     ⟨⟨1597444660, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1705864978 2579890176 :=
  path (face J) hinv route11r1446 (by decide +kernel)

/-- Row (2,11), `t = 1471 + 2187z`: buyer `1735356178 + 2579890176z`. -/
def route11r1471 : Chain :=
  ⟨⟨1735356178, 2579890176⟩, 17,
    [⟨⟨1464206770, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨514179604, 764411904⟩, true, 20, 20⟩,
     ⟨⟨812530738, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r1471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1735356178 2579890176 :=
  path (face J) hinv route11r1471 (by decide +kernel)

/-- Row (2,11), `t = 1498 + 2187z`: buyer `1767206674 + 2579890176z`. -/
def route11r1498 : Chain :=
  ⟨⟨1767206674, 2579890176⟩, 17,
    [⟨⟨698155723, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨827443819, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r1498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1767206674 2579890176 :=
  path (face J) hinv route11r1498 (by decide +kernel)

/-- Row (2,11), `t = 1511 + 2187z`: buyer `1782542098 + 2579890176z`. -/
def route11r1511 : Chain :=
  ⟨⟨1782542098, 2579890176⟩, 17,
    [⟨⟨148545172, 214990848⟩, true, 15, 15⟩,
     ⟨⟨1669248523, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1584482068, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨29342251, 42467328⟩, false, 19, 19⟩,
     ⟨⟨704214091, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨396120466, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1782542098 2579890176 :=
  path (face J) hinv route11r1511 (by decide +kernel)

/-- Row (2,11), `t = 1522 + 2187z`: buyer `1795518226 + 2579890176z`. -/
def route11r1522 : Chain :=
  ⟨⟨1795518226, 2579890176⟩, 17,
    [⟨⟨315262450, 452984832⟩, true, 24, 24⟩,
     ⟨⟨16625170, 23887872⟩, true, 15, 15⟩,
     ⟨⟨840700018, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨23671387, 34012224⟩, false, 6, 6⟩,
     ⟨⟨133001371, 191102976⟩, false, 18, 18⟩,
     ⟨⟨315262459, 452984832⟩, false, 24, 24⟩], 17⟩

theorem row11r1522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1795518226 2579890176 :=
  path (face J) hinv route11r1522 (by decide +kernel)

/-- Row (2,11), `t = 1556 + 2187z`: buyer `1835626258 + 2579890176z`. -/
def route11r1556 : Chain :=
  ⟨⟨1835626258, 2579890176⟩, 17,
    [⟨⟨152968852, 214990848⟩, true, 15, 15⟩,
     ⟨⟨1718958763, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨241728571, 339738624⟩, false, 22, 22⟩,
     ⟨⟨516269908, 725594112⟩, true, 12, 12⟩,
     ⟨⟨407916946, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1835626258 2579890176 :=
  path (face J) hinv route11r1556 (by decide +kernel)

/-- Row (2,11), `t = 1579 + 2187z`: buyer `1862758162 + 2579890176z`. -/
def route11r1579 : Chain :=
  ⟨⟨1862758162, 2579890176⟩, 17,
    [⟨⟨1571702194, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨551928340, 764411904⟩, true, 20, 20⟩,
     ⟨⟨1744366123, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1862758162 2579890176 :=
  path (face J) hinv route11r1579 (by decide +kernel)

/-- Row (2,11), `t = 1582 + 2187z`: buyer `1866297106 + 2579890176z`. -/
def route11r1582 : Chain :=
  ⟨⟨1866297106, 2579890176⟩, 17,
    [⟨⟨163845010, 226492416⟩, true, 23, 23⟩,
     ⟨⟨163845019, 226492416⟩, true, 23, 23⟩,
     ⟨⟨655380082, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1747680139, 2415919104⟩, true, 28, 28⟩], 17⟩

theorem row11r1582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1866297106 2579890176 :=
  path (face J) hinv route11r1582 (by decide +kernel)

/-- Row (2,11), `t = 1591 + 2187z`: buyer `1876913938 + 2579890176z`. -/
def route11r1591 : Chain :=
  ⟨⟨1876913938, 2579890176⟩, 17,
    [⟨⟨329554162, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1757622196, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1876913938 2579890176 :=
  path (face J) hinv route11r1591 (by decide +kernel)

/-- Row (2,11), `t = 1592 + 2187z`: buyer `1878093586 + 2579890176z`. -/
def route11r1592 : Chain :=
  ⟨⟨1878093586, 2579890176⟩, 17,
    [⟨⟨156507796, 214990848⟩, true, 15, 15⟩,
     ⟨⟨219840859, 301989888⟩, false, 25, 25⟩,
     ⟨⟨417354130, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1878093586 2579890176 :=
  path (face J) hinv route11r1592 (by decide +kernel)

/-- Row (2,11), `t = 1646 + 2187z`: buyer `1941794578 + 2579890176z`. -/
def route11r1646 : Chain :=
  ⟨⟨1941794578, 2579890176⟩, 17,
    [⟨⟨161816212, 214990848⟩, true, 15, 15⟩,
     ⟨⟨1534257586, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1726039828, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨113648626, 150994944⟩, false, 24, 24⟩,
     ⟨⟨340945876, 452984832⟩, true, 24, 24⟩,
     ⟨⟨431509906, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1941794578 2579890176 :=
  path (face J) hinv route11r1646 (by decide +kernel)

/-- Row (2,11), `t = 1653 + 2187z`: buyer `1950052114 + 2579890176z`. -/
def route11r1653 : Chain :=
  ⟨⟨1950052114, 2579890176⟩, 17,
    [⟨⟨684791947, 905969664⟩, false, 25, 25⟩,
     ⟨⟨228263986, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1826111899, 2415919104⟩, true, 28, 28⟩], 17⟩

theorem row11r1653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1950052114 2579890176 :=
  path (face J) hinv route11r1653 (by decide +kernel)

/-- Row (2,11), `t = 1662 + 2187z`: buyer `1960668946 + 2579890176z`. -/
def route11r1662 : Chain :=
  ⟨⟨1960668946, 2579890176⟩, 17,
    [⟨⟨1032780331, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨36308683, 47775744⟩, false, 16, 16⟩,
     ⟨⟨435704203, 573308928⟩, true, 18, 18⟩,
     ⟨⟨459013483, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1549170523, 2038431744⟩, true, 23, 23⟩], 17⟩

theorem row11r1662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1960668946 2579890176 :=
  path (face J) hinv route11r1662 (by decide +kernel)

/-- Row (2,11), `t = 1718 + 2187z`: buyer `2026729234 + 2579890176z`. -/
def route11r1718 : Chain :=
  ⟨⟨2026729234, 2579890176⟩, 17,
    [⟨⟨168894100, 214990848⟩, true, 15, 15⟩,
     ⟨⟨800683156, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1897915627, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨450384274, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2026729234 2579890176 :=
  path (face J) hinv route11r1718 (by decide +kernel)

/-- Row (2,11), `t = 1724 + 2187z`: buyer `2033807122 + 2579890176z`. -/
def route11r1724 : Chain :=
  ⟨⟨2033807122, 2579890176⟩, 17,
    [⟨⟨1904543659, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2033807122 2579890176 :=
  path (face J) hinv route11r1724 (by decide +kernel)

/-- Row (2,11), `t = 1745 + 2187z`: buyer `2058579730 + 2579890176z`. -/
def route11r1745 : Chain :=
  ⟨⟨2058579730, 2579890176⟩, 17,
    [⟨⟨1927741780, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3765106, 4718592⟩, false, 19, 19⟩,
     ⟨⟨361451467, 452984832⟩, false, 24, 24⟩,
     ⟨⟨2010331, 2519424⟩, true, 7, 7⟩,
     ⟨⟨457462162, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2058579730 2579890176 :=
  path (face J) hinv route11r1745 (by decide +kernel)

/-- Row (2,11), `t = 1761 + 2187z`: buyer `2077454098 + 2579890176z`. -/
def route11r1761 : Chain :=
  ⟨⟨2077454098, 2579890176⟩, 17,
    [⟨⟨1752851890, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨243177067, 301989888⟩, true, 25, 25⟩,
     ⟨⟨972708274, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨547148404, 679477248⟩, false, 23, 23⟩], 17⟩

theorem row11r1761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2077454098 2579890176 :=
  path (face J) hinv route11r1761 (by decide +kernel)

/-- Row (2,11), `t = 1835 + 2187z`: buyer `2164748050 + 2579890176z`. -/
def route11r1835 : Chain :=
  ⟨⟨2164748050, 2579890176⟩, 17,
    [⟨⟨180395668, 214990848⟩, true, 15, 15⟩,
     ⟨⟨253395307, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1924220692, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨15837202, 18874368⟩, false, 21, 21⟩,
     ⟨⟨320703346, 382205952⟩, true, 19, 19⟩,
     ⟨⟨481055122, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2164748050 2579890176 :=
  path (face J) hinv route11r1835 (by decide +kernel)

/-- Row (2,11), `t = 1862 + 2187z`: buyer `2196598546 + 2579890176z`. -/
def route11r1862 : Chain :=
  ⟨⟨2196598546, 2579890176⟩, 17,
    [⟨⟨183049876, 214990848⟩, true, 15, 15⟩,
     ⟨⟨385685362, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1952532244, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨257123467, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2145115, 2519424⟩, true, 7, 7⟩,
     ⟨⟨488133010, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2196598546 2579890176 :=
  path (face J) hinv route11r1862 (by decide +kernel)

/-- Row (2,11), `t = 1881 + 2187z`: buyer `2219011858 + 2579890176z`. -/
def route11r1881 : Chain :=
  ⟨⟨2219011858, 2579890176⟩, 17,
    [⟨⟨292215547, 339738624⟩, false, 22, 22⟩,
     ⟨⟨1038988603, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2077977268, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r1881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2219011858 2579890176 :=
  path (face J) hinv route11r1881 (by decide +kernel)

/-- Row (2,11), `t = 1907 + 2187z`: buyer `2249682706 + 2579890176z`. -/
def route11r1907 : Chain :=
  ⟨⟨2249682706, 2579890176⟩, 17,
    [⟨⟨790012018, 905969664⟩, true, 25, 25⟩,
     ⟨⟨374947147, 429981696⟩, false, 16, 16⟩,
     ⟨⟨263337364, 301989888⟩, true, 25, 25⟩,
     ⟨⟨790012180, 905969664⟩, false, 25, 25⟩,
     ⟨⟨118635634, 136048896⟩, false, 8, 8⟩,
     ⟨⟨1687262347, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨499929490, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2249682706 2579890176 :=
  path (face J) hinv route11r1907 (by decide +kernel)

/-- Row (2,11), `t = 1916 + 2187z`: buyer `2260299538 + 2579890176z`. -/
def route11r1916 : Chain :=
  ⟨⟨2260299538, 2579890176⟩, 17,
    [⟨⟨188358292, 214990848⟩, true, 15, 15⟩,
     ⟨⟨529160203, 603979776⟩, false, 26, 26⟩,
     ⟨⟨502288786, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2260299538 2579890176 :=
  path (face J) hinv route11r1916 (by decide +kernel)

/-- Row (2,11), `t = 1936 + 2187z`: buyer `2283892498 + 2579890176z`. -/
def route11r1936 : Chain :=
  ⟨⟨2283892498, 2579890176⟩, 17,
    [⟨⟨1069367131, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r1936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2283892498 2579890176 :=
  path (face J) hinv route11r1936 (by decide +kernel)

/-- Row (2,11), `t = 1963 + 2187z`: buyer `2315742994 + 2579890176z`. -/
def route11r1963 : Chain :=
  ⟨⟨2315742994, 2579890176⟩, 17,
    [⟨⟨1372292146, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨343073035, 382205952⟩, false, 19, 19⟩,
     ⟨⟨76238452, 84934656⟩, true, 20, 20⟩,
     ⟨⟨1084280212, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r1963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2315742994 2579890176 :=
  path (face J) hinv route11r1963 (by decide +kernel)

/-- Row (2,11), `t = 1997 + 2187z`: buyer `2355851026 + 2579890176z`. -/
def route11r1997 : Chain :=
  ⟨⟨2355851026, 2579890176⟩, 17,
    [⟨⟨196320916, 214990848⟩, true, 15, 15⟩,
     ⟨⟨17235307, 18874368⟩, true, 21, 21⟩,
     ⟨⟨174507508, 191102976⟩, false, 18, 18⟩,
     ⟨⟨31058587, 34012224⟩, false, 6, 6⟩,
     ⟨⟨310235563, 339738624⟩, false, 22, 22⟩,
     ⟨⟨523522450, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r1997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2355851026 2579890176 :=
  path (face J) hinv route11r1997 (by decide +kernel)

/-- Row (2,11), `t = 2017 + 2187z`: buyer `2379443986 + 2579890176z`. -/
def route11r2017 : Chain :=
  ⟨⟨2379443986, 2579890176⟩, 17,
    [⟨⟨1410040882, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1410041044, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨470013652, 509607936⟩, false, 21, 21⟩,
     ⟨⟨188217748, 204073344⟩, true, 7, 7⟩,
     ⟨⟨2228212747, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r2017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2379443986 2579890176 :=
  path (face J) hinv route11r2017 (by decide +kernel)

/-- Row (2,11), `t = 2067 + 2187z`: buyer `2438426386 + 2579890176z`. -/
def route11r2067 : Chain :=
  ⟨⟨2438426386, 2579890176⟩, 17,
    [⟨⟨1712584747, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨45156043, 47775744⟩, true, 16, 16⟩,
     ⟨⟨2283446548, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨160554772, 169869312⟩, false, 21, 21⟩,
     ⟨⟨570861595, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r2067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2438426386 2579890176 :=
  path (face J) hinv route11r2067 (by decide +kernel)

/-- Row (2,11), `t = 2081 + 2187z`: buyer `2454941458 + 2579890176z`. -/
def route11r2081 : Chain :=
  ⟨⟨2454941458, 2579890176⟩, 17,
    [⟨⟨1149455899, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r2081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2454941458 2579890176 :=
  path (face J) hinv route11r2081 (by decide +kernel)

/-- Row (2,11), `t = 2108 + 2187z`: buyer `2486791954 + 2579890176z`. -/
def route11r2108 : Chain :=
  ⟨⟨2486791954, 2579890176⟩, 17,
    [⟨⟨2210481739, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1705618, 1769472⟩, true, 16, 16⟩,
     ⟨⟨1164368980, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r2108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2486791954 2579890176 :=
  path (face J) hinv route11r2108 (by decide +kernel)

/-- Row (2,11), `t = 2121 + 2187z`: buyer `2502127378 + 2579890176z`. -/
def route11r2121 : Chain :=
  ⟨⟨2502127378, 2579890176⟩, 17,
    [⟨⟨585774667, 603979776⟩, true, 26, 26⟩,
     ⟨⟨494247700, 509607936⟩, true, 21, 21⟩,
     ⟨⟨585774676, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r2121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2502127378 2579890176 :=
  path (face J) hinv route11r2121 (by decide +kernel)

/-- Row (2,11), `t = 2159 + 2187z`: buyer `2546954002 + 2579890176z`. -/
def route11r2159 : Chain :=
  ⟨⟨2546954002, 2579890176⟩, 17,
    [⟨⟨2385076267, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨565989778, 573308928⟩, false, 18, 18⟩], 17⟩

theorem row11r2159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2546954002 2579890176 :=
  path (face J) hinv route11r2159 (by decide +kernel)

end CollatzConjecture.UnifiedTernary2187Row11
