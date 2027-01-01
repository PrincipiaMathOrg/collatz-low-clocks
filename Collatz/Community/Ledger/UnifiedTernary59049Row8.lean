import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,8): 134 new classes

Formalizes the 134 new exact face-price Bottom-helper paths of
n-d9e50a3570 on row (2,8) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 134 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 232 mod-19683 classes,
whose 696 lifts are excluded; parents t=1746, 6510, 15187 mod
19683 have all three lifts paid by separate certificates, no
mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row8
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,8), `t = 88 + 59049z`: buyer `12996370 + 8707129344z`. -/
def route8r88 : Chain :=
  ⟨⟨12996370, 8707129344⟩, 14,
    [⟨⟨4563883, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2567179, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨570484, 382205952⟩, true, 19, 19⟩,
     ⟨⟨7212052, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨10268731, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r88_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12996370 8707129344 :=
  path (face J) hinv route8r88 (by decide +kernel)

/-- Row (2,8), `t = 1679 + 59049z`: buyer `247598866 + 8707129344z`. -/
def route8r1679 : Chain :=
  ⟨⟨247598866, 8707129344⟩, 14,
    [⟨⟨68699890, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨97816843, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨68699899, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨18340660, 644972544⟩, true, 15, 15⟩,
     ⟨⟨3622843, 127401984⟩, false, 19, 19⟩,
     ⟨⟨231862123, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r1679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247598866 8707129344 :=
  path (face J) hinv route8r1679 (by decide +kernel)

/-- Row (2,8), `t = 1746 + 59049z`: buyer `257478418 + 8707129344z`. -/
def route8r1746 : Chain :=
  ⟨⟨257478418, 8707129344⟩, 14,
    [⟨⟨26790418, 905969664⟩, true, 25, 25⟩,
     ⟨⟨142882228, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨142882219, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2232532, 75497472⟩, true, 23, 23⟩,
     ⟨⟨80371252, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r1746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257478418 8707129344 :=
  path (face J) hinv route8r1746 (by decide +kernel)

/-- Row (2,8), `t = 1769 + 59049z`: buyer `260869906 + 8707129344z`. -/
def route8r1769 : Chain :=
  ⟨⟨260869906, 8707129344⟩, 14,
    [⟨⟨137412955, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨9047755, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1908523, 63700992⟩, true, 18, 18⟩,
     ⟨⟨72382132, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r1769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260869906 8707129344 :=
  path (face J) hinv route8r1769 (by decide +kernel)

/-- Row (2,8), `t = 2704 + 59049z`: buyer `398741266 + 8707129344z`. -/
def route8r2704 : Chain :=
  ⟨⟨398741266, 8707129344⟩, 14,
    [⟨⟨236291122, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨19690930, 429981696⟩, true, 16, 16⟩,
     ⟨⟨59072788, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨221273074, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r2704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398741266 8707129344 :=
  path (face J) hinv route8r2704 (by decide +kernel)

/-- Row (2,8), `t = 3036 + 59049z`: buyer `447696658 + 8707129344z`. -/
def route8r3036 : Chain :=
  ⟨⟨447696658, 8707129344⟩, 14,
    [⟨⟨397952587, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨33162715, 644972544⟩, false, 15, 15⟩,
     ⟨⟨248439835, 4831838208⟩, true, 29, 29⟩], 14⟩

theorem row8r3036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 447696658 8707129344 :=
  path (face J) hinv route8r3036 (by decide +kernel)

/-- Row (2,8), `t = 4836 + 59049z`: buyer `713117458 + 8707129344z`. -/
def route8r4836 : Chain :=
  ⟨⟨713117458, 8707129344⟩, 14,
    [⟨⟨633882187, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨13912363, 169869312⟩, false, 21, 21⟩,
     ⟨⟨148398580, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨395729524, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r4836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 713117458 8707129344 :=
  path (face J) hinv route8r4836 (by decide +kernel)

/-- Row (2,8), `t = 5244 + 59049z`: buyer `773279506 + 8707129344z`. -/
def route8r5244 : Chain :=
  ⟨⟨773279506, 8707129344⟩, 14,
    [⟨⟨724131883, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨107278795, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨429115186, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r5244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 773279506 8707129344 :=
  path (face J) hinv route8r5244 (by decide +kernel)

/-- Row (2,8), `t = 5319 + 59049z`: buyer `784338706 + 8707129344z`. -/
def route8r5319 : Chain :=
  ⟨⟨784338706, 8707129344⟩, 14,
    [⟨⟨217626130, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨413149618, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨619724404, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r5319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 784338706 8707129344 :=
  path (face J) hinv route8r5319 (by decide +kernel)

/-- Row (2,8), `t = 6025 + 59049z`: buyer `888442642 + 8707129344z`. -/
def route8r6025 : Chain :=
  ⟨⟨888442642, 8707129344⟩, 14,
    [⟨⟨526484530, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨43873714, 429981696⟩, true, 16, 16⟩,
     ⟨⟨4333204, 42467328⟩, true, 19, 19⟩,
     ⟨⟨493022548, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r6025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 888442642 8707129344 :=
  path (face J) hinv route8r6025 (by decide +kernel)

/-- Row (2,8), `t = 6322 + 59049z`: buyer `932237074 + 8707129344z`. -/
def route8r6322 : Chain :=
  ⟨⟨932237074, 8707129344⟩, 14,
    [⟨⟨552436786, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨436493170, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨387993970, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨64665739, 603979776⟩, false, 26, 26⟩,
     ⟨⟨775988020, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r6322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 932237074 8707129344 :=
  path (face J) hinv route8r6322 (by decide +kernel)

/-- Row (2,8), `t = 6439 + 59049z`: buyer `949489426 + 8707129344z`. -/
def route8r6439 : Chain :=
  ⟨⟨949489426, 8707129344⟩, 14,
    [⟨⟨187553467, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨263449522, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨889142356, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r6439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 949489426 8707129344 :=
  path (face J) hinv route8r6439 (by decide +kernel)

/-- Row (2,8), `t = 6510 + 59049z`: buyer `959958802 + 8707129344z`. -/
def route8r6510 : Chain :=
  ⟨⟨959958802, 8707129344⟩, 14,
    [⟨⟨599297554, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨532708939, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨399531700, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r6510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 959958802 8707129344 :=
  path (face J) hinv route8r6510 (by decide +kernel)

/-- Row (2,8), `t = 6777 + 59049z`: buyer `999329554 + 8707129344z`. -/
def route8r6777 : Chain :=
  ⟨⟨999329554, 8707129344⟩, 14,
    [⟨⟨554556907, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨789593716, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r6777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 999329554 8707129344 :=
  path (face J) hinv route8r6777 (by decide +kernel)

/-- Row (2,8), `t = 7104 + 59049z`: buyer `1047547666 + 8707129344z`. -/
def route8r7104 : Chain :=
  ⟨⟨1047547666, 8707129344⟩, 14,
    [⟨⟨931153483, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨145328635, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨871971796, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r7104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1047547666 8707129344 :=
  path (face J) hinv route8r7104 (by decide +kernel)

/-- Row (2,8), `t = 7117 + 59049z`: buyer `1049464594 + 8707129344z`. -/
def route8r7117 : Chain :=
  ⟨⟨1049464594, 8707129344⟩, 14,
    [⟨⟨982763371, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨655175602, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨582378292, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r7117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1049464594 8707129344 :=
  path (face J) hinv route8r7117 (by decide +kernel)

/-- Row (2,8), `t = 8156 + 59049z`: buyer `1202671378 + 8707129344z`. -/
def route8r8156 : Chain :=
  ⟨⟨1202671378, 8707129344⟩, 14,
    [⟨⟨1126232731, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨633505906, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨667397170, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r8156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1202671378 8707129344 :=
  path (face J) hinv route8r8156 (by decide +kernel)

/-- Row (2,8), `t = 8269 + 59049z`: buyer `1219333906 + 8707129344z`. -/
def route8r8269 : Chain :=
  ⟨⟨1219333906, 8707129344⟩, 14,
    [⟨⟨285459058, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨676643698, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨190306036, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨963424315, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r8269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1219333906 8707129344 :=
  path (face J) hinv route8r8269 (by decide +kernel)

/-- Row (2,8), `t = 8504 + 59049z`: buyer `1253986066 + 8707129344z`. -/
def route8r8504 : Chain :=
  ⟨⟨1253986066, 8707129344⟩, 14,
    [⟨⟨695873179, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨660535867, 4586471424⟩, false, 21, 21⟩], 14⟩

theorem row8r8504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1253986066 8707129344 :=
  path (face J) hinv route8r8504 (by decide +kernel)

/-- Row (2,8), `t = 8573 + 59049z`: buyer `1264160530 + 8707129344z`. -/
def route8r8573 : Chain :=
  ⟨⟨1264160530, 8707129344⟩, 14,
    [⟨⟨665895259, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨87689899, 603979776⟩, true, 26, 26⟩,
     ⟨⟨701519284, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r8573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1264160530 8707129344 :=
  path (face J) hinv route8r8573 (by decide +kernel)

/-- Row (2,8), `t = 8603 + 59049z`: buyer `1268584210 + 8707129344z`. -/
def route8r8603 : Chain :=
  ⟨⟨1268584210, 8707129344⟩, 14,
    [⟨⟨1055961172, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨652564, 4478976⟩, false, 11, 11⟩,
     ⟨⟨87996763, 603979776⟩, true, 26, 26⟩,
     ⟨⟨351987058, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1055961163, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r8603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1268584210 8707129344 :=
  path (face J) hinv route8r8603 (by decide +kernel)

/-- Row (2,8), `t = 9267 + 59049z`: buyer `1366494994 + 8707129344z`. -/
def route8r9267 : Chain :=
  ⟨⟨1366494994, 8707129344⟩, 14,
    [⟨⟨479866555, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨379153819, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r9267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1366494994 8707129344 :=
  path (face J) hinv route8r9267 (by decide +kernel)

/-- Row (2,8), `t = 10134 + 59049z`: buyer `1494339346 + 8707129344z`. -/
def route8r10134 : Chain :=
  ⟨⟨1494339346, 8707129344⟩, 14,
    [⟨⟨885534427, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨116613586, 679477248⟩, true, 23, 23⟩,
     ⟨⟨829252171, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r10134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1494339346 8707129344 :=
  path (face J) hinv route8r10134 (by decide +kernel)

/-- Row (2,8), `t = 10189 + 59049z`: buyer `1502449426 + 8707129344z`. -/
def route8r10189 : Chain :=
  ⟨⟨1502449426, 8707129344⟩, 14,
    [⟨⟨416876347, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨312657202, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1187120530, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r10189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1502449426 8707129344 :=
  path (face J) hinv route8r10189 (by decide +kernel)

/-- Row (2,8), `t = 10456 + 59049z`: buyer `1541820178 + 8707129344z`. -/
def route8r10456 : Chain :=
  ⟨⟨1541820178, 8707129344⟩, 14,
    [⟨⟨360956530, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨427800331, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1082869588, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1218228283, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r10456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1541820178 8707129344 :=
  path (face J) hinv route8r10456 (by decide +kernel)

/-- Row (2,8), `t = 10749 + 59049z`: buyer `1585024786 + 8707129344z`. -/
def route8r10749 : Chain :=
  ⟨⟨1585024786, 8707129344⟩, 14,
    [⟨⟨1408910923, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨8696980, 47775744⟩, true, 16, 16⟩,
     ⟨⟨879576148, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r10749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1585024786 8707129344 :=
  path (face J) hinv route8r10749 (by decide +kernel)

/-- Row (2,8), `t = 11157 + 59049z`: buyer `1645186834 + 8707129344z`. -/
def route8r11157 : Chain :=
  ⟨⟨1645186834, 8707129344⟩, 14,
    [⟨⟨770311531, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨912961810, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r11157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1645186834 8707129344 :=
  path (face J) hinv route8r11157 (by decide +kernel)

/-- Row (2,8), `t = 11961 + 59049z`: buyer `1763741458 + 8707129344z`. -/
def route8r11961 : Chain :=
  ⟨⟨1763741458, 8707129344⟩, 14,
    [⟨⟨489375604, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2150578, 10616832⟩, false, 17, 17⟩,
     ⟨⟨183515860, 905969664⟩, false, 25, 25⟩,
     ⟨⟨825821362, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1393573492, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r11961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1763741458 8707129344 :=
  path (face J) hinv route8r11961 (by decide +kernel)

/-- Row (2,8), `t = 13131 + 59049z`: buyer `1936264978 + 8707129344z`. -/
def route8r13131 : Chain :=
  ⟨⟨1936264978, 8707129344⟩, 14,
    [⟨⟨1147416283, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨1074489499, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨9443755, 42467328⟩, true, 19, 19⟩,
     ⟨⟨679950388, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r13131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1936264978 8707129344 :=
  path (face J) hinv route8r13131 (by decide +kernel)

/-- Row (2,8), `t = 15187 + 59049z`: buyer `2239434514 + 8707129344z`. -/
def route8r15187 : Chain :=
  ⟨⟨2239434514, 8707129344⟩, 14,
    [⟨⟨442357435, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨621363547, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨24575410, 95551488⟩, true, 17, 17⟩,
     ⟨⟨2097101908, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r15187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2239434514 8707129344 :=
  path (face J) hinv route8r15187 (by decide +kernel)

/-- Row (2,8), `t = 15192 + 59049z`: buyer `2240171794 + 8707129344z`. -/
def route8r15192 : Chain :=
  ⟨⟨2240171794, 8707129344⟩, 14,
    [⟨⟨932352148, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨310784050, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨524448082, 2038431744⟩, false, 23, 23⟩], 14⟩

theorem row8r15192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2240171794 8707129344 :=
  path (face J) hinv route8r15192 (by decide +kernel)

/-- Row (2,8), `t = 15570 + 59049z`: buyer `2295910162 + 8707129344z`. -/
def route8r15570 : Chain :=
  ⟨⟨2295910162, 8707129344⟩, 14,
    [⟨⟨403122772, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨238887595, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1274067028, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r15570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2295910162 8707129344 :=
  path (face J) hinv route8r15570 (by decide +kernel)

/-- Row (2,8), `t = 15759 + 59049z`: buyer `2323779346 + 8707129344z`. -/
def route8r15759 : Chain :=
  ⟨⟨2323779346, 8707129344⟩, 14,
    [⟨⟨1934298676, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨40297906, 150994944⟩, false, 24, 24⟩,
     ⟨⟨483574987, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨918036244, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨816032251, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r15759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2323779346 8707129344 :=
  path (face J) hinv route8r15759 (by decide +kernel)

/-- Row (2,8), `t = 15964 + 59049z`: buyer `2354007826 + 8707129344z`. -/
def route8r15964 : Chain :=
  ⟨⟨2354007826, 8707129344⟩, 14,
    [⟨⟨653153554, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨551098315, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1959460660, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1859956795, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r15964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2354007826 8707129344 :=
  path (face J) hinv route8r15964 (by decide +kernel)

/-- Row (2,8), `t = 16662 + 59049z`: buyer `2456932114 + 8707129344z`. -/
def route8r16662 : Chain :=
  ⟨⟨2456932114, 8707129344⟩, 14,
    [⟨⟨2183939659, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨2045134036, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨85213972, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1363422772, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r16662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2456932114 8707129344 :=
  path (face J) hinv route8r16662 (by decide +kernel)

/-- Row (2,8), `t = 16690 + 59049z`: buyer `2461060882 + 8707129344z`. -/
def route8r16690 : Chain :=
  ⟨⟨2461060882, 8707129344⟩, 14,
    [⟨⟨1458406450, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1365713947, 4831838208⟩, true, 29, 29⟩], 14⟩

theorem row8r16690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2461060882 8707129344 :=
  path (face J) hinv route8r16690 (by decide +kernel)

/-- Row (2,8), `t = 17422 + 59049z`: buyer `2568998674 + 8707129344z`. -/
def route8r17422 : Chain :=
  ⟨⟨2568998674, 8707129344⟩, 14,
    [⟨⟨1425611755, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2405719828, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨451072468, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨2029826107, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r17422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2568998674 8707129344 :=
  path (face J) hinv route8r17422 (by decide +kernel)

/-- Row (2,8), `t = 17495 + 59049z`: buyer `2579762962 + 8707129344z`. -/
def route8r17495 : Chain :=
  ⟨⟨2579762962, 8707129344⟩, 14,
    [⟨⟨1431585172, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨679443787, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨764374258, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨1451116756, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨1358887483, 4586471424⟩, false, 21, 21⟩], 14⟩

theorem row8r17495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2579762962 8707129344 :=
  path (face J) hinv route8r17495 (by decide +kernel)

/-- Row (2,8), `t = 17584 + 59049z`: buyer `2592886546 + 8707129344z`. -/
def route8r17584 : Chain :=
  ⟨⟨2592886546, 8707129344⟩, 14,
    [⟨⟨910533547, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨512175115, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨113816692, 382205952⟩, true, 19, 19⟩,
     ⟨⟨1438867828, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2048700475, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r17584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2592886546 8707129344 :=
  path (face J) hinv route8r17584 (by decide +kernel)

/-- Row (2,8), `t = 19204 + 59049z`: buyer `2831765266 + 8707129344z`. -/
def route8r19204 : Chain :=
  ⟨⟨2831765266, 8707129344⟩, 14,
    [⟨⟨662946418, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨392857138, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨98214283, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1988839252, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨2237444155, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r19204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2831765266 8707129344 :=
  path (face J) hinv route8r19204 (by decide +kernel)

/-- Row (2,8), `t = 19218 + 59049z`: buyer `2833829650 + 8707129344z`. -/
def route8r19218 : Chain :=
  ⟨⟨2833829650, 8707129344⟩, 14,
    [⟨⟨2518959691, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨884572948, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1572574132, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r19218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2833829650 8707129344 :=
  path (face J) hinv route8r19218 (by decide +kernel)

/-- Row (2,8), `t = 19241 + 59049z`: buyer `2837221138 + 8707129344z`. -/
def route8r19241 : Chain :=
  ⟨⟨2837221138, 8707129344⟩, 14,
    [⟨⟨787228084, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨147605266, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1992671083, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r19241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2837221138 8707129344 :=
  path (face J) hinv route8r19241 (by decide +kernel)

/-- Row (2,8), `t = 19893 + 59049z`: buyer `2933362450 + 8707129344z`. -/
def route8r19893 : Chain :=
  ⟨⟨2933362450, 8707129344⟩, 14,
    [⟨⟨2607433291, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨1627807762, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r19893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2933362450 8707129344 :=
  path (face J) hinv route8r19893 (by decide +kernel)

/-- Row (2,8), `t = 19970 + 59049z`: buyer `2944716562 + 8707129344z`. -/
def route8r19970 : Chain :=
  ⟨⟨2944716562, 8707129344⟩, 14,
    [⟨⟨1634108491, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨919186075, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2068168555, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r19970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2944716562 8707129344 :=
  path (face J) hinv route8r19970 (by decide +kernel)

/-- Row (2,8), `t = 21150 + 59049z`: buyer `3118714642 + 8707129344z`. -/
def route8r21150 : Chain :=
  ⟨⟨3118714642, 8707129344⟩, 14,
    [⟨⟨865332532, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1095186484, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r21150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3118714642 8707129344 :=
  path (face J) hinv route8r21150 (by decide +kernel)

/-- Row (2,8), `t = 21429 + 59049z`: buyer `3159854866 + 8707129344z`. -/
def route8r21429 : Chain :=
  ⟨⟨3159854866, 8707129344⟩, 14,
    [⟨⟨328780306, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1972681867, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨369877780, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨6849586, 18874368⟩, true, 21, 21⟩,
     ⟨⟨986340916, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r21429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3159854866 8707129344 :=
  path (face J) hinv route8r21429 (by decide +kernel)

/-- Row (2,8), `t = 21438 + 59049z`: buyer `3161181970 + 8707129344z`. -/
def route8r21438 : Chain :=
  ⟨⟨3161181970, 8707129344⟩, 14,
    [⟨⟨1480132756, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2960265547, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1754231410, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r21438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3161181970 8707129344 :=
  path (face J) hinv route8r21438 (by decide +kernel)

/-- Row (2,8), `t = 21748 + 59049z`: buyer `3206893330 + 8707129344z`. -/
def route8r21748 : Chain :=
  ⟨⟨3206893330, 8707129344⟩, 14,
    [⟨⟨633460411, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨444899467, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨3003071572, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r21748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3206893330 8707129344 :=
  path (face J) hinv route8r21748 (by decide +kernel)

/-- Row (2,8), `t = 21875 + 59049z`: buyer `3225620242 + 8707129344z`. -/
def route8r21875 : Chain :=
  ⟨⟨3225620242, 8707129344⟩, 14,
    [⟨⟨1789990075, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1789990066, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2265456187, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r21875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3225620242 8707129344 :=
  path (face J) hinv route8r21875 (by decide +kernel)

/-- Row (2,8), `t = 22962 + 59049z`: buyer `3385904914 + 8707129344z`. -/
def route8r22962 : Chain :=
  ⟨⟨3385904914, 8707129344⟩, 14,
    [⟨⟨3009693259, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨939468331, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨939468340, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r22962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3385904914 8707129344 :=
  path (face J) hinv route8r22962 (by decide +kernel)

/-- Row (2,8), `t = 22979 + 59049z`: buyer `3388411666 + 8707129344z`. -/
def route8r22979 : Chain :=
  ⟨⟨3388411666, 8707129344⟩, 14,
    [⟨⟨2115368722, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1880327755, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1410245812, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r22979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3388411666 8707129344 :=
  path (face J) hinv route8r22979 (by decide +kernel)

/-- Row (2,8), `t = 23064 + 59049z`: buyer `3400945426 + 8707129344z`. -/
def route8r23064 : Chain :=
  ⟨⟨3400945426, 8707129344⟩, 14,
    [⟨⟨1887283099, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1061596747, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨796197556, 2038431744⟩, false, 23, 23⟩], 14⟩

theorem row8r23064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3400945426 8707129344 :=
  path (face J) hinv route8r23064 (by decide +kernel)

/-- Row (2,8), `t = 23281 + 59049z`: buyer `3432943378 + 8707129344z`. -/
def route8r23281 : Chain :=
  ⟨⟨3432943378, 8707129344⟩, 14,
    [⟨⟨2143169650, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2857559563, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨476259922, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r23281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3432943378 8707129344 :=
  path (face J) hinv route8r23281 (by decide +kernel)

/-- Row (2,8), `t = 24039 + 59049z`: buyer `3544715026 + 8707129344z`. -/
def route8r24039 : Chain :=
  ⟨⟨3544715026, 8707129344⟩, 14,
    [⟨⟨2100571867, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨1967065003, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨32821435, 80621568⟩, true, 12, 12⟩,
     ⟨⟨245883124, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1106474068, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r24039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3544715026 8707129344 :=
  path (face J) hinv route8r24039 (by decide +kernel)

/-- Row (2,8), `t = 24067 + 59049z`: buyer `3548843794 + 8707129344z`. -/
def route8r24067 : Chain :=
  ⟨⟨3548843794, 8707129344⟩, 14,
    [⟨⟨1969356187, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2492466418, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r24067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3548843794 8707129344 :=
  path (face J) hinv route8r24067 (by decide +kernel)

/-- Row (2,8), `t = 24791 + 59049z`: buyer `3655601938 + 8707129344z`. -/
def route8r24791 : Chain :=
  ⟨⟨3655601938, 8707129344⟩, 14,
    [⟨⟨2028599371, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨53488459, 127401984⟩, false, 19, 19⟩,
     ⟨⟨2567446075, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r24791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3655601938 8707129344 :=
  path (face J) hinv route8r24791 (by decide +kernel)

/-- Row (2,8), `t = 25406 + 59049z`: buyer `3746287378 + 8707129344z`. -/
def route8r25406 : Chain :=
  ⟨⟨3746287378, 8707129344⟩, 14,
    [⟨⟨2078923348, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1039461652, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2338788763, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r25406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3746287378 8707129344 :=
  path (face J) hinv route8r25406 (by decide +kernel)

/-- Row (2,8), `t = 25450 + 59049z`: buyer `3752775442 + 8707129344z`. -/
def route8r25450 : Chain :=
  ⟨⟨3752775442, 8707129344⟩, 14,
    [⟨⟨1976770603, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2082523762, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r25450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3752775442 8707129344 :=
  path (face J) hinv route8r25450 (by decide +kernel)

/-- Row (2,8), `t = 25717 + 59049z`: buyer `3792146194 + 8707129344z`. -/
def route8r25717 : Chain :=
  ⟨⟨3792146194, 8707129344⟩, 14,
    [⟨⟨749065915, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨2104371730, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r25717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3792146194 8707129344 :=
  path (face J) hinv route8r25717 (by decide +kernel)

/-- Row (2,8), `t = 26108 + 59049z`: buyer `3849801490 + 8707129344z`. -/
def route8r26108 : Chain :=
  ⟨⟨3849801490, 8707129344⟩, 14,
    [⟨⟨1068183163, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨21123739, 47775744⟩, false, 16, 16⟩,
     ⟨⟨1351919314, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r26108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3849801490 8707129344 :=
  path (face J) hinv route8r26108 (by decide +kernel)

/-- Row (2,8), `t = 26193 + 59049z`: buyer `3862335250 + 8707129344z`. -/
def route8r26193 : Chain :=
  ⟨⟨3862335250, 8707129344⟩, 14,
    [⟨⟨535830418, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1607491252, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r26193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3862335250 8707129344 :=
  path (face J) hinv route8r26193 (by decide +kernel)

/-- Row (2,8), `t = 26787 + 59049z`: buyer `3949924114 + 8707129344z`. -/
def route8r26787 : Chain :=
  ⟨⟨3949924114, 8707129344⟩, 14,
    [⟨⟨3511043659, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨1095963634, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1095963643, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3287890900, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r26787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3949924114 8707129344 :=
  path (face J) hinv route8r26787 (by decide +kernel)

/-- Row (2,8), `t = 26906 + 59049z`: buyer `3967471378 + 8707129344z`. -/
def route8r26906 : Chain :=
  ⟨⟨3967471378, 8707129344⟩, 14,
    [⟨⟨1393240978, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2201664754, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r26906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3967471378 8707129344 :=
  path (face J) hinv route8r26906 (by decide +kernel)

/-- Row (2,8), `t = 27626 + 59049z`: buyer `4073639698 + 8707129344z`. -/
def route8r27626 : Chain :=
  ⟨⟨4073639698, 8707129344⟩, 14,
    [⟨⟨2260580626, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r27626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4073639698 8707129344 :=
  path (face J) hinv route8r27626 (by decide +kernel)

/-- Row (2,8), `t = 28419 + 59049z`: buyer `4190572306 + 8707129344z`. -/
def route8r28419 : Chain :=
  ⟨⟨4190572306, 8707129344⟩, 14,
    [⟨⟨3924230491, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨116404786, 241864704⟩, false, 12, 12⟩,
     ⟨⟨2325469915, 4831838208⟩, true, 29, 29⟩], 14⟩

theorem row8r28419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4190572306 8707129344 :=
  path (face J) hinv route8r28419 (by decide +kernel)

/-- Row (2,8), `t = 28430 + 59049z`: buyer `4192194322 + 8707129344z`. -/
def route8r28430 : Chain :=
  ⟨⟨4192194322, 8707129344⟩, 14,
    [⟨⟨1163185012, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2326370068, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨436194388, 905969664⟩, false, 25, 25⟩,
     ⟨⟨2208234043, 4586471424⟩, false, 21, 21⟩], 14⟩

theorem row8r28430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4192194322 8707129344 :=
  path (face J) hinv route8r28430 (by decide +kernel)

/-- Row (2,8), `t = 28609 + 59049z`: buyer `4218588946 + 8707129344z`. -/
def route8r28609 : Chain :=
  ⟨⟨4218588946, 8707129344⟩, 14,
    [⟨⟨2222137387, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨219470356, 452984832⟩, true, 24, 24⟩,
     ⟨⟨36578395, 75497472⟩, true, 23, 23⟩,
     ⟨⟨2341017163, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2633644306, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r28609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4218588946 8707129344 :=
  path (face J) hinv route8r28609 (by decide +kernel)

/-- Row (2,8), `t = 29038 + 59049z`: buyer `4281847570 + 8707129344z`. -/
def route8r29038 : Chain :=
  ⟨⟨4281847570, 8707129344⟩, 14,
    [⟨⟨845797051, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨445522708, 905969664⟩, true, 25, 25⟩,
     ⟨⟨2376121204, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r29038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4281847570 8707129344 :=
  path (face J) hinv route8r29038 (by decide +kernel)

/-- Row (2,8), `t = 29217 + 59049z`: buyer `4308242194 + 8707129344z`. -/
def route8r29217 : Chain :=
  ⟨⟨4308242194, 8707129344⟩, 14,
    [⟨⟨3829548619, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨298846027, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2689614388, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r29217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4308242194 8707129344 :=
  path (face J) hinv route8r29217 (by decide +kernel)

/-- Row (2,8), `t = 29246 + 59049z`: buyer `4312518418 + 8707129344z`. -/
def route8r29246 : Chain :=
  ⟨⟨4312518418, 8707129344⟩, 14,
    [⟨⟨1196570674, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2019213010, 4076863488⟩, false, 24, 24⟩], 14⟩

theorem row8r29246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4312518418 8707129344 :=
  path (face J) hinv route8r29246 (by decide +kernel)

/-- Row (2,8), `t = 29766 + 59049z`: buyer `4389195538 + 8707129344z`. -/
def route8r29766 : Chain :=
  ⟨⟨4389195538, 8707129344⟩, 14,
    [⟨⟨3901507147, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨304461460, 603979776⟩, true, 26, 26⟩,
     ⟨⟨2435691700, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r29766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4389195538 8707129344 :=
  path (face J) hinv route8r29766 (by decide +kernel)

/-- Row (2,8), `t = 30339 + 59049z`: buyer `4473687826 + 8707129344z`. -/
def route8r30339 : Chain :=
  ⟨⟨4473687826, 8707129344⟩, 14,
    [⟨⟨1241289460, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨21819538, 42467328⟩, false, 19, 19⟩,
     ⟨⟨1767382804, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨1571006971, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r30339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4473687826 8707129344 :=
  path (face J) hinv route8r30339 (by decide +kernel)

/-- Row (2,8), `t = 30627 + 59049z`: buyer `4516155154 + 8707129344z`. -/
def route8r30627 : Chain :=
  ⟨⟨4516155154, 8707129344⟩, 14,
    [⟨⟨2676240091, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨2506145266, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1585920052, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r30627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4516155154 8707129344 :=
  path (face J) hinv route8r30627 (by decide +kernel)

/-- Row (2,8), `t = 30878 + 59049z`: buyer `4553166610 + 8707129344z`. -/
def route8r30878 : Chain :=
  ⟨⟨4553166610, 8707129344⟩, 14,
    [⟨⟨2398375828, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2526683995, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r30878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4553166610 8707129344 :=
  path (face J) hinv route8r30878 (by decide +kernel)

/-- Row (2,8), `t = 30929 + 59049z`: buyer `4560686866 + 8707129344z`. -/
def route8r30929 : Chain :=
  ⟨⟨4560686866, 8707129344⟩, 14,
    [⟨⟨2402337115, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1265428603, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r30929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4560686866 8707129344 :=
  path (face J) hinv route8r30929 (by decide +kernel)

/-- Row (2,8), `t = 31675 + 59049z`: buyer `4670689042 + 8707129344z`. -/
def route8r31675 : Chain :=
  ⟨⟨4670689042, 8707129344⟩, 14,
    [⟨⟨615070162, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨691953940, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨2591900596, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r31675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4670689042 8707129344 :=
  path (face J) hinv route8r31675 (by decide +kernel)

/-- Row (2,8), `t = 32017 + 59049z`: buyer `4721118994 + 8707129344z`. -/
def route8r32017 : Chain :=
  ⟨⟨4721118994, 8707129344⟩, 14,
    [⟨⟨654971410, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨12952315, 23887872⟩, false, 15, 15⟩,
     ⟨⟨621711154, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1964914228, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r32017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4721118994 8707129344 :=
  path (face J) hinv route8r32017 (by decide +kernel)

/-- Row (2,8), `t = 32047 + 59049z`: buyer `4725542674 + 8707129344z`. -/
def route8r32047 : Chain :=
  ⟨⟨4725542674, 8707129344⟩, 14,
    [⟨⟨829724914, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨983377675, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨4425199444, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1475066539, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2622340468, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r32047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4725542674 8707129344 :=
  path (face J) hinv route8r32047 (by decide +kernel)

/-- Row (2,8), `t = 32253 + 59049z`: buyer `4755918610 + 8707129344z`. -/
def route8r32253 : Chain :=
  ⟨⟨4755918610, 8707129344⟩, 14,
    [⟨⟨2639196955, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨132108850, 241864704⟩, false, 12, 12⟩,
     ⟨⟨2226822427, 4076863488⟩, true, 24, 24⟩], 14⟩

theorem row8r32253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4755918610 8707129344 :=
  path (face J) hinv route8r32253 (by decide +kernel)

/-- Row (2,8), `t = 32683 + 59049z`: buyer `4819324690 + 8707129344z`. -/
def route8r32683 : Chain :=
  ⟨⟨4819324690, 8707129344⟩, 14,
    [⟨⟨951965371, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨668595700, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4513021012, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r32683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4819324690 8707129344 :=
  path (face J) hinv route8r32683 (by decide +kernel)

/-- Row (2,8), `t = 33436 + 59049z`: buyer `4930359058 + 8707129344z`. -/
def route8r33436 : Chain :=
  ⟨⟨4930359058, 8707129344⟩, 14,
    [⟨⟨1367999506, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨324632692, 573308928⟩, false, 18, 18⟩,
     ⟨⟨121737259, 214990848⟩, true, 15, 15⟩,
     ⟨⟨3895592338, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r33436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4930359058 8707129344 :=
  path (face J) hinv route8r33436 (by decide +kernel)

/-- Row (2,8), `t = 33943 + 59049z`: buyer `5005119250 + 8707129344z`. -/
def route8r33943 : Chain :=
  ⟨⟨5005119250, 8707129344⟩, 14,
    [⟨⟨2965996594, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨2777485627, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨741499156, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨4166228404, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r33943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5005119250 8707129344 :=
  path (face J) hinv route8r33943 (by decide +kernel)

/-- Row (2,8), `t = 34542 + 59049z`: buyer `5093445394 + 8707129344z`. -/
def route8r34542 : Chain :=
  ⟨⟨5093445394, 8707129344⟩, 14,
    [⟨⟨3018338011, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨706625083, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨125764084, 214990848⟩, false, 15, 15⟩,
     ⟨⟨2826500338, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r34542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5093445394 8707129344 :=
  path (face J) hinv route8r34542 (by decide +kernel)

/-- Row (2,8), `t = 34550 + 59049z`: buyer `5094625042 + 8707129344z`. -/
def route8r34550 : Chain :=
  ⟨⟨5094625042, 8707129344⟩, 14,
    [⟨⟨2827154962, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3578117995, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r34550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5094625042 8707129344 :=
  path (face J) hinv route8r34550 (by decide +kernel)

/-- Row (2,8), `t = 34870 + 59049z`: buyer `5141810962 + 8707129344z`. -/
def route8r34870 : Chain :=
  ⟨⟨5141810962, 8707129344⟩, 14,
    [⟨⟨1015666363, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨2407505428, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1426669876, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4815010900, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r34870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5141810962 8707129344 :=
  path (face J) hinv route8r34870 (by decide +kernel)

/-- Row (2,8), `t = 34894 + 59049z`: buyer `5145349906 + 8707129344z`. -/
def route8r34894 : Chain :=
  ⟨⟨5145349906, 8707129344⟩, 14,
    [⟨⟨2855303659, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4065461650, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r34894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5145349906 8707129344 :=
  path (face J) hinv route8r34894 (by decide +kernel)

/-- Row (2,8), `t = 35234 + 59049z`: buyer `5195484946 + 8707129344z`. -/
def route8r35234 : Chain :=
  ⟨⟨5195484946, 8707129344⟩, 14,
    [⟨⟨2883125044, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨67573243, 113246208⟩, false, 22, 22⟩,
     ⟨⟨2736716347, 4586471424⟩, false, 21, 21⟩], 14⟩

theorem row8r35234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5195484946 8707129344 :=
  path (face J) hinv route8r35234 (by decide +kernel)

/-- Row (2,8), `t = 36565 + 59049z`: buyer `5391748882 + 8707129344z`. -/
def route8r36565 : Chain :=
  ⟨⟨5391748882, 8707129344⟩, 14,
    [⟨⟨3366042283, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1496018836, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨140251771, 226492416⟩, false, 23, 23⟩,
     ⟨⟨748009396, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r36565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5391748882 8707129344 :=
  path (face J) hinv route8r36565 (by decide +kernel)

/-- Row (2,8), `t = 36616 + 59049z`: buyer `5399269138 + 8707129344z`. -/
def route8r36616 : Chain :=
  ⟨⟨5399269138, 8707129344⟩, 14,
    [⟨⟨3199566898, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨399945844, 644972544⟩, false, 15, 15⟩,
     ⟨⟨149979691, 241864704⟩, true, 12, 12⟩,
     ⟨⟨632013076, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1498105396, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r36616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5399269138 8707129344 :=
  path (face J) hinv route8r36616 (by decide +kernel)

/-- Row (2,8), `t = 36935 + 59049z`: buyer `5446307602 + 8707129344z`. -/
def route8r36935 : Chain :=
  ⟨⟨5446307602, 8707129344⟩, 14,
    [⟨⟨755578450, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2868836923, 4586471424⟩, false, 21, 21⟩], 14⟩

theorem row8r36935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5446307602 8707129344 :=
  path (face J) hinv route8r36935 (by decide +kernel)

/-- Row (2,8), `t = 38554 + 59049z`: buyer `5685038866 + 8707129344z`. -/
def route8r38554 : Chain :=
  ⟨⟨5685038866, 8707129344⟩, 14,
    [⟨⟨3154792690, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2994588370, 4586471424⟩, false, 21, 21⟩], 14⟩

theorem row8r38554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5685038866 8707129344 :=
  path (face J) hinv route8r38554 (by decide +kernel)

/-- Row (2,8), `t = 38654 + 59049z`: buyer `5699784466 + 8707129344z`. -/
def route8r38654 : Chain :=
  ⟨⟨5699784466, 8707129344⟩, 14,
    [⟨⟨3002355604, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1581487723, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r38654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5699784466 8707129344 :=
  path (face J) hinv route8r38654 (by decide +kernel)

/-- Row (2,8), `t = 38955 + 59049z`: buyer `5744168722 + 8707129344z`. -/
def route8r38955 : Chain :=
  ⟨⟨5744168722, 8707129344⟩, 14,
    [⟨⟨5105927755, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨2017156699, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨212746996, 322486272⟩, true, 14, 14⟩,
     ⟨⟨3187605556, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r38955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5744168722 8707129344 :=
  path (face J) hinv route8r38955 (by decide +kernel)

/-- Row (2,8), `t = 39156 + 59049z`: buyer `5773807378 + 8707129344z`. -/
def route8r39156 : Chain :=
  ⟨⟨5773807378, 8707129344⟩, 14,
    [⟨⟨2027564731, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2886903730, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨3604559563, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨95042098, 143327232⟩, true, 16, 16⟩,
     ⟨⟨1602026452, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r39156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5773807378 8707129344 :=
  path (face J) hinv route8r39156 (by decide +kernel)

/-- Row (2,8), `t = 39851 + 59049z`: buyer `5876289298 + 8707129344z`. -/
def route8r39851 : Chain :=
  ⟨⟨5876289298, 8707129344⟩, 14,
    [⟨⟨1630461547, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3668538475, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r39851_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5876289298 8707129344 :=
  path (face J) hinv route8r39851 (by decide +kernel)

/-- Row (2,8), `t = 40078 + 59049z`: buyer `5909761810 + 8707129344z`. -/
def route8r40078 : Chain :=
  ⟨⟨5909761810, 8707129344⟩, 14,
    [⟨⟨1639748980, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2075307796, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨1383538546, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨614905867, 905969664⟩, false, 25, 25⟩,
     ⟨⟨4669441426, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r40078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5909761810 8707129344 :=
  path (face J) hinv route8r40078 (by decide +kernel)

/-- Row (2,8), `t = 40112 + 59049z`: buyer `5914775314 + 8707129344z`. -/
def route8r40112 : Chain :=
  ⟨⟨5914775314, 8707129344⟩, 14,
    [⟨⟨1846282555, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨3282280084, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4923420139, 7247757312⟩, true, 28, 28⟩], 14⟩

theorem row8r40112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5914775314 8707129344 :=
  path (face J) hinv route8r40112 (by decide +kernel)

/-- Row (2,8), `t = 40829 + 59049z`: buyer `6020501266 + 8707129344z`. -/
def route8r40829 : Chain :=
  ⟨⟨6020501266, 8707129344⟩, 14,
    [⟨⟨417618811, 603979776⟩, true, 26, 26⟩,
     ⟨⟨4228390459, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r40829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6020501266 8707129344 :=
  path (face J) hinv route8r40829 (by decide +kernel)

/-- Row (2,8), `t = 40892 + 59049z`: buyer `6029790994 + 8707129344z`. -/
def route8r40892 : Chain :=
  ⟨⟨6029790994, 8707129344⟩, 14,
    [⟨⟨3176186203, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3346105627, 4831838208⟩, true, 29, 29⟩], 14⟩

theorem row8r40892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6029790994 8707129344 :=
  path (face J) hinv route8r40892 (by decide +kernel)

/-- Row (2,8), `t = 41112 + 59049z`: buyer `6062231314 + 8707129344z`. -/
def route8r41112 : Chain :=
  ⟨⟨6062231314, 8707129344⟩, 14,
    [⟨⟨630770194, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3784621195, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨709616404, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨841026772, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1892310580, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r41112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6062231314 8707129344 :=
  path (face J) hinv route8r41112 (by decide +kernel)

/-- Row (2,8), `t = 41121 + 59049z`: buyer `6063558418 + 8707129344z`. -/
def route8r41121 : Chain :=
  ⟨⟨6063558418, 8707129344⟩, 14,
    [⟨⟨1682422075, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1892724850, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1682422066, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4790959732, 6879707136⟩, false, 20, 20⟩], 14⟩

theorem row8r41121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6063558418 8707129344 :=
  path (face J) hinv route8r41121 (by decide +kernel)

/-- Row (2,8), `t = 42287 + 59049z`: buyer `6235492114 + 8707129344z`. -/
def route8r42287 : Chain :=
  ⟨⟨6235492114, 8707129344⟩, 14,
    [⟨⟨432531892, 603979776⟩, true, 26, 26⟩,
     ⟨⟨81099730, 113246208⟩, false, 22, 22⟩,
     ⟨⟨4379385403, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r42287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6235492114 8707129344 :=
  path (face J) hinv route8r42287 (by decide +kernel)

/-- Row (2,8), `t = 42625 + 59049z`: buyer `6285332242 + 8707129344z`. -/
def route8r42625 : Chain :=
  ⟨⟨6285332242, 8707129344⟩, 14,
    [⟨⟨1655396146, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1743956443, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5231869300, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r42625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6285332242 8707129344 :=
  path (face J) hinv route8r42625 (by decide +kernel)

/-- Row (2,8), `t = 43420 + 59049z`: buyer `6402559762 + 8707129344z`. -/
def route8r43420 : Chain :=
  ⟨⟨6402559762, 8707129344⟩, 14,
    [⟨⟨3794109490, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1498907467, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨5204539, 7077888⟩, true, 18, 18⟩,
     ⟨⟨3552965812, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r43420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6402559762 8707129344 :=
  path (face J) hinv route8r43420 (by decide +kernel)

/-- Row (2,8), `t = 43739 + 59049z`: buyer `6449598226 + 8707129344z`. -/
def route8r43739 : Chain :=
  ⟨⟨6449598226, 8707129344⟩, 14,
    [⟨⟨3579068818, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨111845899, 150994944⟩, false, 24, 24⟩,
     ⟨⟨1789534324, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3397319227, 4586471424⟩, false, 21, 21⟩], 14⟩

theorem row8r43739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6449598226 8707129344 :=
  path (face J) hinv route8r43739 (by decide +kernel)

/-- Row (2,8), `t = 44252 + 59049z`: buyer `6525243154 + 8707129344z`. -/
def route8r44252 : Chain :=
  ⟨⟨6525243154, 8707129344⟩, 14,
    [⟨⟨3055257883, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3262621618, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨815655403, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨2036838610, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨859291291, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2900108116, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨20139643, 26873856⟩, false, 12, 12⟩,
     ⟨⟨3866811508, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1810523188, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r44252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6525243154 8707129344 :=
  path (face J) hinv route8r44252 (by decide +kernel)

/-- Row (2,8), `t = 45805 + 59049z`: buyer `6754242322 + 8707129344z`. -/
def route8r45805 : Chain :=
  ⟨⟨6754242322, 8707129344⟩, 14,
    [⟨⟨1334171323, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3748124683, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1054160011, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨6324960340, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r45805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6754242322 8707129344 :=
  path (face J) hinv route8r45805 (by decide +kernel)

/-- Row (2,8), `t = 45876 + 59049z`: buyer `6764711698 + 8707129344z`. -/
def route8r45876 : Chain :=
  ⟨⟨6764711698, 8707129344⟩, 14,
    [⟨⟨6013077067, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨2111588020, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨263948500, 339738624⟩, true, 22, 22⟩,
     ⟨⟨469241803, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2815450804, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r45876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6764711698 8707129344 :=
  path (face J) hinv route8r45876 (by decide +kernel)

/-- Row (2,8), `t = 45915 + 59049z`: buyer `6770462482 + 8707129344z`. -/
def route8r45915 : Chain :=
  ⟨⟨6770462482, 8707129344⟩, 14,
    [⟨⟨6340149595, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3757125682, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r45915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6770462482 8707129344 :=
  path (face J) hinv route8r45915 (by decide +kernel)

/-- Row (2,8), `t = 46071 + 59049z`: buyer `6793465618 + 8707129344z`. -/
def route8r46071 : Chain :=
  ⟨⟨6793465618, 8707129344⟩, 14,
    [⟨⟨4025757403, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨6361690708, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1884945394, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r46071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6793465618 8707129344 :=
  path (face J) hinv route8r46071 (by decide +kernel)

/-- Row (2,8), `t = 47390 + 59049z`: buyer `6987960082 + 8707129344z`. -/
def route8r47390 : Chain :=
  ⟨⟨6987960082, 8707129344⟩, 14,
    [⟨⟨1938910699, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4907867707, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r47390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6987960082 8707129344 :=
  path (face J) hinv route8r47390 (by decide +kernel)

/-- Row (2,8), `t = 47969 + 59049z`: buyer `7073337106 + 8707129344z`. -/
def route8r47969 : Chain :=
  ⟨⟨7073337106, 8707129344⟩, 14,
    [⟨⟨5887799380, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨245324980, 301989888⟩, false, 25, 25⟩,
     ⟨⟨5887799371, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r47969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7073337106 8707129344 :=
  path (face J) hinv route8r47969 (by decide +kernel)

/-- Row (2,8), `t = 48099 + 59049z`: buyer `7092506386 + 8707129344z`. -/
def route8r48099 : Chain :=
  ⟨⟨7092506386, 8707129344⟩, 14,
    [⟨⟨1400988916, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3935837170, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r48099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7092506386 8707129344 :=
  path (face J) hinv route8r48099 (by decide +kernel)

/-- Row (2,8), `t = 48144 + 59049z`: buyer `7099141906 + 8707129344z`. -/
def route8r48144 : Chain :=
  ⟨⟨7099141906, 8707129344⟩, 14,
    [⟨⟨6310348363, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨738659890, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3939519412, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r48144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7099141906 8707129344 :=
  path (face J) hinv route8r48144 (by decide +kernel)

/-- Row (2,8), `t = 48401 + 59049z`: buyer `7137038098 + 8707129344z`. -/
def route8r48401 : Chain :=
  ⟨⟨7137038098, 8707129344⟩, 14,
    [⟨⟨1980274555, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5012569963, 6115295232⟩, false, 23, 23⟩], 14⟩

theorem row8r48401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7137038098 8707129344 :=
  path (face J) hinv route8r48401 (by decide +kernel)

/-- Row (2,8), `t = 48879 + 59049z`: buyer `7207522066 + 8707129344z`. -/
def route8r48879 : Chain :=
  ⟨⟨7207522066, 8707129344⟩, 14,
    [⟨⟨4271124187, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨1999831348, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨177963508, 214990848⟩, false, 15, 15⟩,
     ⟨⟨2999747026, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r48879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7207522066 8707129344 :=
  path (face J) hinv route8r48879 (by decide +kernel)

/-- Row (2,8), `t = 48900 + 59049z`: buyer `7210618642 + 8707129344z`. -/
def route8r48900 : Chain :=
  ⟨⟨7210618642, 8707129344⟩, 14,
    [⟨⟨6409438795, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨62521579, 75497472⟩, true, 23, 23⟩,
     ⟨⟨250086322, 301989888⟩, true, 25, 25⟩,
     ⟨⟨4501553716, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r48900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7210618642 8707129344 :=
  path (face J) hinv route8r48900 (by decide +kernel)

/-- Row (2,8), `t = 49073 + 59049z`: buyer `7236128530 + 8707129344z`. -/
def route8r49073 : Chain :=
  ⟨⟨7236128530, 8707129344⟩, 14,
    [⟨⟨3388109563, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2007768619, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨19852210, 23887872⟩, true, 15, 15⟩,
     ⟨⟨2007768628, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r49073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7236128530 8707129344 :=
  path (face J) hinv route8r49073 (by decide +kernel)

/-- Row (2,8), `t = 49608 + 59049z`: buyer `7315017490 + 8707129344z`. -/
def route8r49608 : Chain :=
  ⟨⟨7315017490, 8707129344⟩, 14,
    [⟨⟨4059315028, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2029657492, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨67731643, 80621568⟩, true, 12, 12⟩,
     ⟨⟨4566729403, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r49608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7315017490 8707129344 :=
  path (face J) hinv route8r49608 (by decide +kernel)

/-- Row (2,8), `t = 50283 + 59049z`: buyer `7414550290 + 8707129344z`. -/
def route8r50283 : Chain :=
  ⟨⟨7414550290, 8707129344⟩, 14,
    [⟨⟨4393807579, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨1028637163, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨96434731, 113246208⟩, true, 22, 22⟩,
     ⟨⟨2314433620, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r50283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7414550290 8707129344 :=
  path (face J) hinv route8r50283 (by decide +kernel)

/-- Row (2,8), `t = 52366 + 59049z`: buyer `7721701138 + 8707129344z`. -/
def route8r52366 : Chain :=
  ⟨⟨7721701138, 8707129344⟩, 14,
    [⟨⟨1525274299, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨677899666, 764411904⟩, false, 20, 20⟩,
     ⟨⟨4284995419, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1205154964, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨7230930004, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r52366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7721701138 8707129344 :=
  path (face J) hinv route8r52366 (by decide +kernel)

/-- Row (2,8), `t = 52831 + 59049z`: buyer `7790268178 + 8707129344z`. -/
def route8r52831 : Chain :=
  ⟨⟨7790268178, 8707129344⟩, 14,
    [⟨⟨2051757874, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨4323045394, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r52831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7790268178 8707129344 :=
  path (face J) hinv route8r52831 (by decide +kernel)

/-- Row (2,8), `t = 53307 + 59049z`: buyer `7860457234 + 8707129344z`. -/
def route8r53307 : Chain :=
  ⟨⟨7860457234, 8707129344⟩, 14,
    [⟨⟨1090498834, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨57506770, 63700992⟩, false, 18, 18⟩,
     ⟨⟨64695115, 71663616⟩, true, 15, 15⟩,
     ⟨⟨345040651, 382205952⟩, true, 19, 19⟩,
     ⟨⟨1380162610, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨306702802, 339738624⟩, true, 22, 22⟩,
     ⟨⟨3271496500, 3623878656⟩, false, 27, 27⟩], 14⟩

theorem row8r53307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7860457234 8707129344 :=
  path (face J) hinv route8r53307 (by decide +kernel)

/-- Row (2,8), `t = 53626 + 59049z`: buyer `7907495698 + 8707129344z`. -/
def route8r53626 : Chain :=
  ⟨⟨7907495698, 8707129344⟩, 14,
    [⟨⟨4685923378, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨2194049170, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6582147508, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r53626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7907495698 8707129344 :=
  path (face J) hinv route8r53626 (by decide +kernel)

/-- Row (2,8), `t = 54553 + 59049z`: buyer `8044187410 + 8707129344z`. -/
def route8r54553 : Chain :=
  ⟨⟨8044187410, 8707129344⟩, 14,
    [⟨⟨1588975291, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1883229931, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨4463952427, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7532919892, 8153726976⟩, false, 25, 25⟩], 14⟩

theorem row8r54553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8044187410 8707129344 :=
  path (face J) hinv route8r54553 (by decide +kernel)

/-- Row (2,8), `t = 54897 + 59049z`: buyer `8094912274 + 8707129344z`. -/
def route8r54897 : Chain :=
  ⟨⟨8094912274, 8707129344⟩, 14,
    [⟨⟨3790210411, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨56214667, 60466176⟩, false, 10, 10⟩,
     ⟨⟨1263403378, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨1798869259, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨842268916, 905969664⟩, true, 25, 25⟩,
     ⟨⟨2246050612, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r54897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8094912274 8707129344 :=
  path (face J) hinv route8r54897 (by decide +kernel)

/-- Row (2,8), `t = 55125 + 59049z`: buyer `8128532242 + 8707129344z`. -/
def route8r55125 : Chain :=
  ⟨⟨8128532242, 8707129344⟩, 14,
    [⟨⟨6766136884, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨281922418, 301989888⟩, false, 25, 25⟩,
     ⟨⟨3211271956, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨2854463995, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r55125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8128532242 8707129344 :=
  path (face J) hinv route8r55125 (by decide +kernel)

/-- Row (2,8), `t = 55461 + 59049z`: buyer `8178077458 + 8707129344z`. -/
def route8r55461 : Chain :=
  ⟨⟨8178077458, 8707129344⟩, 14,
    [⟨⟨7269402187, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨4538251954, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1134562987, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨425461195, 452984832⟩, false, 24, 24⟩,
     ⟨⟨5105533492, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r55461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8178077458 8707129344 :=
  path (face J) hinv route8r55461 (by decide +kernel)

/-- Row (2,8), `t = 55997 + 59049z`: buyer `8257113874 + 8707129344z`. -/
def route8r55997 : Chain :=
  ⟨⟨8257113874, 8707129344⟩, 14,
    [⟨⟨2291055796, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨120817396, 127401984⟩, false, 19, 19⟩,
     ⟨⟨2899617490, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r55997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8257113874 8707129344 :=
  path (face J) hinv route8r55997 (by decide +kernel)

/-- Row (2,8), `t = 56520 + 59049z`: buyer `8334233362 + 8707129344z`. -/
def route8r56520 : Chain :=
  ⟨⟨8334233362, 8707129344⟩, 14,
    [⟨⟨4938804955, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨4624907419, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1097512210, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2601510427, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r56520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8334233362 8707129344 :=
  path (face J) hinv route8r56520 (by decide +kernel)

/-- Row (2,8), `t = 56726 + 59049z`: buyer `8364609298 + 8707129344z`. -/
def route8r56726 : Chain :=
  ⟨⟨8364609298, 8707129344⟩, 14,
    [⟨⟨4641763915, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2937366226, 3057647616⟩, false, 22, 22⟩], 14⟩

theorem row8r56726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8364609298 8707129344 :=
  path (face J) hinv route8r56726 (by decide +kernel)

/-- Row (2,8), `t = 58145 + 59049z`: buyer `8573849362 + 8707129344z`. -/
def route8r58145 : Chain :=
  ⟨⟨8573849362, 8707129344⟩, 14,
    [⟨⟨4516266331, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2411395156, 2448880128⟩, false, 9, 9⟩,
     ⟨⟨952649938, 967458816⟩, true, 14, 14⟩,
     ⟨⟨1189469332, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨7136815924, 7247757312⟩, false, 28, 28⟩], 14⟩

theorem row8r58145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8573849362 8707129344 :=
  path (face J) hinv route8r58145 (by decide +kernel)

/-- Row (2,8), `t = 58538 + 59049z`: buyer `8631799570 + 8707129344z`. -/
def route8r58538 : Chain :=
  ⟨⟨8631799570, 8707129344⟩, 14,
    [⟨⟨6062388724, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨568348939, 573308928⟩, false, 18, 18⟩,
     ⟨⟨126299764, 127401984⟩, true, 19, 19⟩,
     ⟨⟨4790035531, 4831838208⟩, false, 29, 29⟩], 14⟩

theorem row8r58538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8631799570 8707129344 :=
  path (face J) hinv route8r58538 (by decide +kernel)

/-- Row (2,8), `t = 58797 + 59049z`: buyer `8669990674 + 8707129344z`. -/
def route8r58797 : Chain :=
  ⟨⟨8669990674, 8707129344⟩, 14,
    [⟨⟨4811228884, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3608421652, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨5412632491, 5435817984⟩, false, 26, 26⟩], 14⟩

theorem row8r58797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8669990674 8707129344 :=
  path (face J) hinv route8r58797 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row8
