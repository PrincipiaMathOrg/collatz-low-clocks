import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,12): 529 new classes

Formalizes the 529 new exact face-price Bottom-helper paths of
n-eadc9dfd13 on row (2,12) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 529 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 3805 mod-19683 classes,
whose 11415 lifts are excluded; parents t=4119, 7593, 8233, 10680, 10896, 14776 mod 19683 have all three lifts paid by separate certificates, no
mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row12
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 136 + 59049z`: buyer `321548050 + 139314069504z`. -/
def route12r136 : Chain :=
  ⟨⟨321548050, 139314069504⟩, 18,
    [⟨⟨22304539, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321548050 139314069504 :=
  path (face J) hinv route12r136 (by decide +kernel)

/-- Row (2,12), `t = 176 + 59049z`: buyer `415919890 + 139314069504z`. -/
def route12r176 : Chain :=
  ⟨⟨415919890, 139314069504⟩, 18,
    [⟨⟨115402987, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨43276123, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨115402996, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨389485108, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415919890 139314069504 :=
  path (face J) hinv route12r176 (by decide +kernel)

/-- Row (2,12), `t = 261 + 59049z`: buyer `616460050 + 139314069504z`. -/
def route12r261 : Chain :=
  ⟨⟨616460050, 139314069504⟩, 18,
    [⟨⟨72159931, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨487079947, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨342091531, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨288639730, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 616460050 139314069504 :=
  path (face J) hinv route12r261 (by decide +kernel)

/-- Row (2,12), `t = 682 + 59049z`: buyer `1609723666 + 139314069504z`. -/
def route12r682 : Chain :=
  ⟨⟨1609723666, 139314069504⟩, 18,
    [⟨⟨111660283, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨251235595, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1339923412, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1609723666 139314069504 :=
  path (face J) hinv route12r682 (by decide +kernel)

/-- Row (2,12), `t = 917 + 59049z`: buyer `2164158226 + 139314069504z`. -/
def route12r917 : Chain :=
  ⟨⟨2164158226, 139314069504⟩, 18,
    [⟨⟨300238516, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨94997323, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨569984059, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2164158226 139314069504 :=
  path (face J) hinv route12r917 (by decide +kernel)

/-- Row (2,12), `t = 922 + 59049z`: buyer `2175954706 + 139314069504z`. -/
def route12r922 : Chain :=
  ⟨⟨2175954706, 139314069504⟩, 18,
    [⟨⟨301875067, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨75468763, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨764121268, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2175954706 139314069504 :=
  path (face J) hinv route12r922 (by decide +kernel)

/-- Row (2,12), `t = 943 + 59049z`: buyer `2225499922 + 139314069504z`. -/
def route12r943 : Chain :=
  ⟨⟨2225499922, 139314069504⟩, 18,
    [⟨⟨154374292, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨77187115, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨390759931, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2225499922 139314069504 :=
  path (face J) hinv route12r943 (by decide +kernel)

/-- Row (2,12), `t = 1033 + 59049z`: buyer `2437836562 + 139314069504z`. -/
def route12r1033 : Chain :=
  ⟨⟨2437836562, 139314069504⟩, 18,
    [⟨⟨2056924594, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨570723508, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1352826100, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r1033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2437836562 139314069504 :=
  path (face J) hinv route12r1033 (by decide +kernel)

/-- Row (2,12), `t = 1036 + 59049z`: buyer `2444914450 + 139314069504z`. -/
def route12r1036 : Chain :=
  ⟨⟨2444914450, 139314069504⟩, 18,
    [⟨⟨1287856171, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨47698354, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨169594228, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2444914450 139314069504 :=
  path (face J) hinv route12r1036 (by decide +kernel)

/-- Row (2,12), `t = 1195 + 59049z`: buyer `2820042514 + 139314069504z`. -/
def route12r1195 : Chain :=
  ⟨⟨2820042514, 139314069504⟩, 18,
    [⟨⟨835568146, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2347384852, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1564923250, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r1195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2820042514 139314069504 :=
  path (face J) hinv route12r1195 (by decide +kernel)

/-- Row (2,12), `t = 1270 + 59049z`: buyer `2996989714 + 139314069504z`. -/
def route12r1270 : Chain :=
  ⟨⟨2996989714, 139314069504⟩, 18,
    [⟨⟨2528710066, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨1871005915, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨8222194, 382205952⟩, true, 19, 19⟩,
     ⟨⟨831558187, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r1270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2996989714 139314069504 :=
  path (face J) hinv route12r1270 (by decide +kernel)

/-- Row (2,12), `t = 1488 + 59049z`: buyer `3511316242 + 139314069504z`. -/
def route12r1488 : Chain :=
  ⟨⟨3511316242, 139314069504⟩, 18,
    [⟨⟨1948531051, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10837396, 429981696⟩, true, 16, 16⟩,
     ⟨⟨1948531060, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r1488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3511316242 139314069504 :=
  path (face J) hinv route12r1488 (by decide +kernel)

/-- Row (2,12), `t = 1967 + 59049z`: buyer `4641419026 + 139314069504z`. -/
def route12r1967 : Chain :=
  ⟨⟨4641419026, 139314069504⟩, 18,
    [⟨⟨2202860980, 66119763456⟩, false, 9, 9⟩,
     ⟨⟨1222431346, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2575657819, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r1967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4641419026 139314069504 :=
  path (face J) hinv route12r1967 (by decide +kernel)

/-- Row (2,12), `t = 2014 + 59049z`: buyer `4752305938 + 139314069504z`. -/
def route12r2014 : Chain :=
  ⟨⟨4752305938, 139314069504⟩, 18,
    [⟨⟨156454516, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨556282738, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨704045332, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨2637192178, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r2014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4752305938 139314069504 :=
  path (face J) hinv route12r2014 (by decide +kernel)

/-- Row (2,12), `t = 2018 + 59049z`: buyer `4761743122 + 139314069504z`. -/
def route12r2018 : Chain :=
  ⟨⟨4761743122, 139314069504⟩, 18,
    [⟨⟨660607282, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2972732788, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r2018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4761743122 139314069504 :=
  path (face J) hinv route12r2018 (by decide +kernel)

/-- Row (2,12), `t = 2080 + 59049z`: buyer `4908019474 + 139314069504z`. -/
def route12r2080 : Chain :=
  ⟨⟨4908019474, 139314069504⟩, 18,
    [⟨⟨2723602123, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r2080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4908019474 139314069504 :=
  path (face J) hinv route12r2080 (by decide +kernel)

/-- Row (2,12), `t = 2089 + 59049z`: buyer `4929253138 + 139314069504z`. -/
def route12r2089 : Chain :=
  ⟨⟨4929253138, 139314069504⟩, 18,
    [⟨⟨4159057330, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨3077308459, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1025769547, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨769327156, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1367692651, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r2089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4929253138 139314069504 :=
  path (face J) hinv route12r2089 (by decide +kernel)

/-- Row (2,12), `t = 2453 + 59049z`: buyer `5788036882 + 139314069504z`. -/
def route12r2453 : Chain :=
  ⟨⟨5788036882, 139314069504⟩, 18,
    [⟨⟨381105307, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1016280820, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1605974635, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r2453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5788036882 139314069504 :=
  path (face J) hinv route12r2453 (by decide +kernel)

/-- Row (2,12), `t = 2737 + 59049z`: buyer `6458076946 + 139314069504z`. -/
def route12r2737 : Chain :=
  ⟨⟨6458076946, 139314069504⟩, 18,
    [⟨⟨3401785387, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨26576443, 573308928⟩, false, 18, 18⟩,
     ⟨⟨335978740, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨895943476, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r2737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6458076946 139314069504 :=
  path (face J) hinv route12r2737 (by decide +kernel)

/-- Row (2,12), `t = 2746 + 59049z`: buyer `6479310610 + 139314069504z`. -/
def route12r2746 : Chain :=
  ⟨⟨6479310610, 139314069504⟩, 18,
    [⟨⟨4045001716, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨639931915, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨3595557106, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4550626738, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1516875643, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r2746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6479310610 139314069504 :=
  path (face J) hinv route12r2746 (by decide +kernel)

/-- Row (2,12), `t = 2946 + 59049z`: buyer `6951169810 + 139314069504z`. -/
def route12r2946 : Chain :=
  ⟨⟨6951169810, 139314069504⟩, 18,
    [⟨⟨6178817611, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨3857405554, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6509371636, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r2946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6951169810 139314069504 :=
  path (face J) hinv route12r2946 (by decide +kernel)

/-- Row (2,12), `t = 3008 + 59049z`: buyer `7097446162 + 139314069504z`. -/
def route12r3008 : Chain :=
  ⟨⟨7097446162, 139314069504⟩, 18,
    [⟨⟨984644596, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1476966907, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨4984763284, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r3008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7097446162 139314069504 :=
  path (face J) hinv route12r3008 (by decide +kernel)

/-- Row (2,12), `t = 3101 + 59049z`: buyer `7316860690 + 139314069504z`. -/
def route12r3101 : Chain :=
  ⟨⟨7316860690, 139314069504⟩, 18,
    [⟨⟨4567880107, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5138865298, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨190328338, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1015084468, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r3101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7316860690 139314069504 :=
  path (face J) hinv route12r3101 (by decide +kernel)

/-- Row (2,12), `t = 3535 + 59049z`: buyer `8340795154 + 139314069504z`. -/
def route12r3535 : Chain :=
  ⟨⟨8340795154, 139314069504⟩, 18,
    [⟨⟨2603558674, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨137297035, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨804475, 13436928⟩, true, 11, 11⟩,
     ⟨⟨4628548756, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r3535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8340795154 139314069504 :=
  path (face J) hinv route12r3535 (by decide +kernel)

/-- Row (2,12), `t = 3808 + 59049z`: buyer `8984882962 + 139314069504z`. -/
def route12r3808 : Chain :=
  ⟨⟨8984882962, 139314069504⟩, 18,
    [⟨⟨4985971723, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2103456907, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨4985971732, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r3808_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8984882962 139314069504 :=
  path (face J) hinv route12r3808 (by decide +kernel)

/-- Row (2,12), `t = 3833 + 59049z`: buyer `9043865362 + 139314069504z`. -/
def route12r3833 : Chain :=
  ⟨⟨9043865362, 139314069504⟩, 18,
    [⟨⟨1254675691, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2381923387, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r3833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9043865362 139314069504 :=
  path (face J) hinv route12r3833 (by decide +kernel)

/-- Row (2,12), `t = 3898 + 59049z`: buyer `9197219602 + 139314069504z`. -/
def route12r3898 : Chain :=
  ⟨⟨9197219602, 139314069504⟩, 18,
    [⟨⟨7760154034, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨5103803476, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7476274, 113246208⟩, false, 22, 22⟩,
     ⟨⟨3827852596, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4844625940, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1076583547, 16307453952⟩, false, 26, 26⟩], 18⟩

theorem row12r3898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9197219602 139314069504 :=
  path (face J) hinv route12r3898 (by decide +kernel)

/-- Row (2,12), `t = 3970 + 59049z`: buyer `9367088914 + 139314069504z`. -/
def route12r3970 : Chain :=
  ⟨⟨9367088914, 139314069504⟩, 18,
    [⟨⟨2923913746, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5198068882, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r3970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9367088914 139314069504 :=
  path (face J) hinv route12r3970 (by decide +kernel)

/-- Row (2,12), `t = 4087 + 59049z`: buyer `9643126546 + 139314069504z`. -/
def route12r4087 : Chain :=
  ⟨⟨9643126546, 139314069504⟩, 18,
    [⟨⟨8136388018, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨2675625076, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨952407595, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨2006718859, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨4013437618, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r4087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9643126546 139314069504 :=
  path (face J) hinv route12r4087 (by decide +kernel)

/-- Row (2,12), `t = 4119 + 59049z`: buyer `9718624018 + 139314069504z`. -/
def route12r4119 : Chain :=
  ⟨⟨9718624018, 139314069504⟩, 18,
    [⟨⟨3839456395, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨1348286482, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8089718644, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨2159694226, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r4119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9718624018 139314069504 :=
  path (face J) hinv route12r4119 (by decide +kernel)

/-- Row (2,12), `t = 4516 + 59049z`: buyer `10655264530 + 139314069504z`. -/
def route12r4516 : Chain :=
  ⟨⟨10655264530, 139314069504⟩, 18,
    [⟨⟨8990379442, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨2217343060, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5612649940, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨5912914834, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r4516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10655264530 139314069504 :=
  path (face J) hinv route12r4516 (by decide +kernel)

/-- Row (2,12), `t = 4562 + 59049z`: buyer `10763792146 + 139314069504z`. -/
def route12r4562 : Chain :=
  ⟨⟨10763792146, 139314069504⟩, 18,
    [⟨⟨1493284987, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2391953842, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨132886315, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨2834908219, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r4562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10763792146 139314069504 :=
  path (face J) hinv route12r4562 (by decide +kernel)

/-- Row (2,12), `t = 4607 + 59049z`: buyer `10869960466 + 139314069504z`. -/
def route12r4607 : Chain :=
  ⟨⟨10869960466, 139314069504⟩, 18,
    [⟨⟨636193387, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2544773554, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1431435124, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨6032055826, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r4607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10869960466 139314069504 :=
  path (face J) hinv route12r4607 (by decide +kernel)

/-- Row (2,12), `t = 4685 + 59049z`: buyer `11053985554 + 139314069504z`. -/
def route12r4685 : Chain :=
  ⟨⟨11053985554, 139314069504⟩, 18,
    [⟨⟨5822675515, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨80870491, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1940891860, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨3067088338, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r4685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11053985554 139314069504 :=
  path (face J) hinv route12r4685 (by decide +kernel)

/-- Row (2,12), `t = 4789 + 59049z`: buyer `11299352338 + 139314069504z`. -/
def route12r4789 : Chain :=
  ⟨⟨11299352338, 139314069504⟩, 18,
    [⟨⟨661324690, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1763532532, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨6270337810, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r4789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11299352338 139314069504 :=
  path (face J) hinv route12r4789 (by decide +kernel)

/-- Row (2,12), `t = 4971 + 59049z`: buyer `11728744210 + 139314069504z`. -/
def route12r4971 : Chain :=
  ⟨⟨11728744210, 139314069504⟩, 18,
    [⟨⟨10425550411, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨1737591796, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨4881465010, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨3254309938, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6508619794, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r4971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11728744210 139314069504 :=
  path (face J) hinv route12r4971 (by decide +kernel)

/-- Row (2,12), `t = 5062 + 59049z`: buyer `11943440146 + 139314069504z`. -/
def route12r5062 : Chain :=
  ⟨⟨11943440146, 139314069504⟩, 18,
    [⟨⟨932028859, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6627760786, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3728115442, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r5062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11943440146 139314069504 :=
  path (face J) hinv route12r5062 (by decide +kernel)

/-- Row (2,12), `t = 5137 + 59049z`: buyer `12120387346 + 139314069504z`. -/
def route12r5137 : Chain :=
  ⟨⟨12120387346, 139314069504⟩, 18,
    [⟨⟨4256267707, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3362976955, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r5137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12120387346 139314069504 :=
  path (face J) hinv route12r5137 (by decide +kernel)

/-- Row (2,12), `t = 5309 + 59049z`: buyer `12526186258 + 139314069504z`. -/
def route12r5309 : Chain :=
  ⟨⟨12526186258, 139314069504⟩, 18,
    [⟨⟨6951143467, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨38661067, 429981696⟩, false, 16, 16⟩,
     ⟨⟨11730054619, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r5309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12526186258 139314069504 :=
  path (face J) hinv route12r5309 (by decide +kernel)

/-- Row (2,12), `t = 5353 + 59049z`: buyer `12629995282 + 139314069504z`. -/
def route12r5353 : Chain :=
  ⟨⟨12629995282, 139314069504⟩, 18,
    [⟨⟨7008750100, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7008750226, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2217612340, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r5353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12629995282 139314069504 :=
  path (face J) hinv route12r5353 (by decide +kernel)

/-- Row (2,12), `t = 5720 + 59049z`: buyer `13495856914 + 139314069504z`. -/
def route12r5720 : Chain :=
  ⟨⟨13495856914, 139314069504⟩, 18,
    [⟨⟨1332924139, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨5331696562, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨7489241803, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r5720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13495856914 139314069504 :=
  path (face J) hinv route12r5720 (by decide +kernel)

/-- Row (2,12), `t = 5861 + 59049z`: buyer `13828517650 + 139314069504z`. -/
def route12r5861 : Chain :=
  ⟨⟨13828517650, 139314069504⟩, 18,
    [⟨⟨3836922427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12949613236, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r5861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13828517650 139314069504 :=
  path (face J) hinv route12r5861 (by decide +kernel)

/-- Row (2,12), `t = 5993 + 59049z`: buyer `14139944722 + 139314069504z`. -/
def route12r5993 : Chain :=
  ⟨⟨14139944722, 139314069504⟩, 18,
    [⟨⟨620683444, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨7846664779, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r5993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14139944722 139314069504 :=
  path (face J) hinv route12r5993 (by decide +kernel)

/-- Row (2,12), `t = 6082 + 59049z`: buyer `14349922066 + 139314069504z`. -/
def route12r6082 : Chain :=
  ⟨⟨14349922066, 139314069504⟩, 18,
    [⟨⟨4251828754, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨7963187275, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7963187563, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2519602228, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r6082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14349922066 139314069504 :=
  path (face J) hinv route12r6082 (by decide +kernel)

/-- Row (2,12), `t = 6175 + 59049z`: buyer `14569336594 + 139314069504z`. -/
def route12r6175 : Chain :=
  ⟨⟨14569336594, 139314069504⟩, 18,
    [⟨⟨9095565106, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨8084946763, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r6175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14569336594 139314069504 :=
  path (face J) hinv route12r6175 (by decide +kernel)

/-- Row (2,12), `t = 6357 + 59049z`: buyer `14998728466 + 139314069504z`. -/
def route12r6357 : Chain :=
  ⟨⟨14998728466, 139314069504⟩, 18,
    [⟨⟨12655177138, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨6242421556, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨8323228747, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r6357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14998728466 139314069504 :=
  path (face J) hinv route12r6357 (by decide +kernel)

/-- Row (2,12), `t = 6382 + 59049z`: buyer `15057710866 + 139314069504z`. -/
def route12r6382 : Chain :=
  ⟨⟨15057710866, 139314069504⟩, 18,
    [⟨⟨7931633707, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨146882098, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨12533939803, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2088989947, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r6382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15057710866 139314069504 :=
  path (face J) hinv route12r6382 (by decide +kernel)

/-- Row (2,12), `t = 6653 + 59049z`: buyer `15697080082 + 139314069504z`. -/
def route12r6653 : Chain :=
  ⟨⟨15697080082, 139314069504⟩, 18,
    [⟨⟨2177691067, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4355382196, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4355382187, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1744120027, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨11024561044, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r6653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15697080082 139314069504 :=
  path (face J) hinv route12r6653 (by decide +kernel)

/-- Row (2,12), `t = 6655 + 59049z`: buyer `15701798674 + 139314069504z`. -/
def route12r6655 : Chain :=
  ⟨⟨15701798674, 139314069504⟩, 18,
    [⟨⟨13070074132, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨8713382770, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3675958354, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r6655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15701798674 139314069504 :=
  path (face J) hinv route12r6655 (by decide +kernel)

/-- Row (2,12), `t = 6746 + 59049z`: buyer `15916494610 + 139314069504z`. -/
def route12r6746 : Chain :=
  ⟨⟨15916494610, 139314069504⟩, 18,
    [⟨⟨13248785611, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨2208130939, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r6746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15916494610 139314069504 :=
  path (face J) hinv route12r6746 (by decide +kernel)

/-- Row (2,12), `t = 6778 + 59049z`: buyer `15991992082 + 139314069504z`. -/
def route12r6778 : Chain :=
  ⟨⟨15991992082, 139314069504⟩, 18,
    [⟨⟨7487791444, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨16452667, 143327232⟩, false, 16, 16⟩,
     ⟨⟨554651218, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r6778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15991992082 139314069504 :=
  path (face J) hinv route12r6778 (by decide +kernel)

/-- Row (2,12), `t = 6971 + 59049z`: buyer `16447336210 + 139314069504z`. -/
def route12r6971 : Chain :=
  ⟨⟨16447336210, 139314069504⟩, 18,
    [⟨⟨9127103122, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2281775572, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9127103131, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r6971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16447336210 139314069504 :=
  path (face J) hinv route12r6971 (by decide +kernel)

/-- Row (2,12), `t = 6992 + 59049z`: buyer `16496881426 + 139314069504z`. -/
def route12r6992 : Chain :=
  ⟨⟨16496881426, 139314069504⟩, 18,
    [⟨⟨9154597204, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨858243412, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨858243403, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨9154597042, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4344857659, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r6992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16496881426 139314069504 :=
  path (face J) hinv route12r6992 (by decide +kernel)

/-- Row (2,12), `t = 7012 + 59049z`: buyer `16544067346 + 139314069504z`. -/
def route12r7012 : Chain :=
  ⟨⟨16544067346, 139314069504⟩, 18,
    [⟨⟨2295195508, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22694194, 191102976⟩, false, 18, 18⟩,
     ⟨⟨10328379796, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r7012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16544067346 139314069504 :=
  path (face J) hinv route12r7012 (by decide +kernel)

/-- Row (2,12), `t = 7018 + 59049z`: buyer `16558223122 + 139314069504z`. -/
def route12r7018 : Chain :=
  ⟨⟨16558223122, 139314069504⟩, 18,
    [⟨⟨13971000754, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨5814684658, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2297159371, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9188637490, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r7018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16558223122 139314069504 :=
  path (face J) hinv route12r7018 (by decide +kernel)

/-- Row (2,12), `t = 7129 + 59049z`: buyer `16820104978 + 139314069504z`. -/
def route12r7129 : Chain :=
  ⟨⟨16820104978, 139314069504⟩, 18,
    [⟨⟨9333963307, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1476662203, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4429986580, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨9333963316, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r7129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16820104978 139314069504 :=
  path (face J) hinv route12r7129 (by decide +kernel)

/-- Row (2,12), `t = 7220 + 59049z`: buyer `17034800914 + 139314069504z`. -/
def route12r7220 : Chain :=
  ⟨⟨17034800914, 139314069504⟩, 18,
    [⟨⟨9453104299, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨664671403, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨9453104308, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r7220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17034800914 139314069504 :=
  path (face J) hinv route12r7220 (by decide +kernel)

/-- Row (2,12), `t = 7311 + 59049z`: buyer `17249496850 + 139314069504z`. -/
def route12r7311 : Chain :=
  ⟨⟨17249496850, 139314069504⟩, 18,
    [⟨⟨15332886091, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨56087371, 452984832⟩, true, 24, 24⟩,
     ⟨⟨9572245300, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r7311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17249496850 139314069504 :=
  path (face J) hinv route12r7311 (by decide +kernel)

/-- Row (2,12), `t = 7426 + 59049z`: buyer `17520815890 + 139314069504z`. -/
def route12r7426 : Chain :=
  ⟨⟨17520815890, 139314069504⟩, 18,
    [⟨⟨9722808091, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r7426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17520815890 139314069504 :=
  path (face J) hinv route12r7426 (by decide +kernel)

/-- Row (2,12), `t = 7478 + 59049z`: buyer `17643499282 + 139314069504z`. -/
def route12r7478 : Chain :=
  ⟨⟨17643499282, 139314069504⟩, 18,
    [⟨⟨2447722162, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2323423828, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨4646847547, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r7478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17643499282 139314069504 :=
  path (face J) hinv route12r7478 (by decide +kernel)

/-- Row (2,12), `t = 7593 + 59049z`: buyer `17914818322 + 139314069504z`. -/
def route12r7593 : Chain :=
  ⟨⟨17914818322, 139314069504⟩, 18,
    [⟨⟨9436612114, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨4970725714, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2519271316, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨16776199252, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1242681364, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3981070738, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r7593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17914818322 139314069504 :=
  path (face J) hinv route12r7593 (by decide +kernel)

/-- Row (2,12), `t = 7637 + 59049z`: buyer `18018627346 + 139314069504z`. -/
def route12r7637 : Chain :=
  ⟨⟨18018627346, 139314069504⟩, 18,
    [⟨⟨5624470162, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨4004139412, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨4999529044, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨83419570, 644972544⟩, false, 15, 15⟩,
     ⟨⟨5624470171, 43486543872⟩, true, 29, 29⟩], 18⟩

theorem row12r7637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18018627346 139314069504 :=
  path (face J) hinv route12r7637 (by decide +kernel)

/-- Row (2,12), `t = 7790 + 59049z`: buyer `18379599634 + 139314069504z`. -/
def route12r7790 : Chain :=
  ⟨⟨18379599634, 139314069504⟩, 18,
    [⟨⟨10199372059, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r7790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18379599634 139314069504 :=
  path (face J) hinv route12r7790 (by decide +kernel)

/-- Row (2,12), `t = 7912 + 59049z`: buyer `18667433746 + 139314069504z`. -/
def route12r7912 : Chain :=
  ⟨⟨18667433746, 139314069504⟩, 18,
    [⟨⟨15750647218, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨17480980468, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨15538648852, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨5179549771, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18667433746 139314069504 :=
  path (face J) hinv route12r7912 (by decide +kernel)

/-- Row (2,12), `t = 8033 + 59049z`: buyer `18952908562 + 139314069504z`. -/
def route12r8033 : Chain :=
  ⟨⟨18952908562, 139314069504⟩, 18,
    [⟨⟨6655616722, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1314689707, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨935946100, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨1403919154, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨11832207508, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r8033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18952908562 139314069504 :=
  path (face J) hinv route12r8033 (by decide +kernel)

/-- Row (2,12), `t = 8048 + 59049z`: buyer `18988298002 + 139314069504z`. -/
def route12r8048 : Chain :=
  ⟨⟨18988298002, 139314069504⟩, 18,
    [⟨⟨5268578203, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨164643067, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨17781451444, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r8048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18988298002 139314069504 :=
  path (face J) hinv route12r8048 (by decide +kernel)

/-- Row (2,12), `t = 8233 + 59049z`: buyer `19424767762 + 139314069504z`. -/
def route12r8233 : Chain :=
  ⟨⟨19424767762, 139314069504⟩, 18,
    [⟨⟨1347420763, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3410658811, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r8233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19424767762 139314069504 :=
  path (face J) hinv route12r8233 (by decide +kernel)

/-- Row (2,12), `t = 8242 + 59049z`: buyer `19446001426 + 139314069504z`. -/
def route12r8242 : Chain :=
  ⟨⟨19446001426, 139314069504⟩, 18,
    [⟨⟨5761778194, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨10791149275, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2023340491, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨8093361970, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r8242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19446001426 139314069504 :=
  path (face J) hinv route12r8242 (by decide +kernel)

/-- Row (2,12), `t = 8290 + 59049z`: buyer `19559247634 + 139314069504z`. -/
def route12r8290 : Chain :=
  ⟨⟨19559247634, 139314069504⟩, 18,
    [⟨⟨10853992891, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r8290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19559247634 139314069504 :=
  path (face J) hinv route12r8290 (by decide +kernel)

/-- Row (2,12), `t = 8676 + 59049z`: buyer `20469935890 + 139314069504z`. -/
def route12r8676 : Chain :=
  ⟨⟨20469935890, 139314069504⟩, 18,
    [⟨⟨11359360171, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1198057492, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨14376690226, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r8676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20469935890 139314069504 :=
  path (face J) hinv route12r8676 (by decide +kernel)

/-- Row (2,12), `t = 8677 + 59049z`: buyer `20472295186 + 139314069504z`. -/
def route12r8677 : Chain :=
  ⟨⟨20472295186, 139314069504⟩, 18,
    [⟨⟨17273499058, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨5391880210, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1198195570, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨11360669419, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r8677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20472295186 139314069504 :=
  path (face J) hinv route12r8677 (by decide +kernel)

/-- Row (2,12), `t = 8690 + 59049z`: buyer `20502966034 + 139314069504z`. -/
def route12r8690 : Chain :=
  ⟨⟨20502966034, 139314069504⟩, 18,
    [⟨⟨12799900756, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨8533267156, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨9599925547, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1422211195, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r8690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20502966034 139314069504 :=
  path (face J) hinv route12r8690 (by decide +kernel)

/-- Row (2,12), `t = 8776 + 59049z`: buyer `20705865490 + 139314069504z`. -/
def route12r8776 : Chain :=
  ⟨⟨20705865490, 139314069504⟩, 18,
    [⟨⟨5745142171, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r8776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20705865490 139314069504 :=
  path (face J) hinv route12r8776 (by decide +kernel)

/-- Row (2,12), `t = 8836 + 59049z`: buyer `20847423250 + 139314069504z`. -/
def route12r8836 : Chain :=
  ⟨⟨20847423250, 139314069504⟩, 18,
    [⟨⟨14641811659, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨11568838843, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r8836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20847423250 139314069504 :=
  path (face J) hinv route12r8836 (by decide +kernel)

/-- Row (2,12), `t = 9001 + 59049z`: buyer `21236707090 + 139314069504z`. -/
def route12r9001 : Chain :=
  ⟨⟨21236707090, 139314069504⟩, 18,
    [⟨⟨19886957515, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨5892431860, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r9001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21236707090 139314069504 :=
  path (face J) hinv route12r9001 (by decide +kernel)

/-- Row (2,12), `t = 9041 + 59049z`: buyer `21331078930 + 139314069504z`. -/
def route12r9041 : Chain :=
  ⟨⟨21331078930, 139314069504⟩, 18,
    [⟨⟨2106773227, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨11837233387, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r9041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21331078930 139314069504 :=
  path (face J) hinv route12r9041 (by decide +kernel)

/-- Row (2,12), `t = 9140 + 59049z`: buyer `21564649234 + 139314069504z`. -/
def route12r9140 : Chain :=
  ⟨⟨21564649234, 139314069504⟩, 18,
    [⟨⟨20194056523, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨5983424155, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r9140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21564649234 139314069504 :=
  path (face J) hinv route12r9140 (by decide +kernel)

/-- Row (2,12), `t = 9223 + 59049z`: buyer `21760470802 + 139314069504z`. -/
def route12r9223 : Chain :=
  ⟨⟨21760470802, 139314069504⟩, 18,
    [⟨⟨12075515371, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r9223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21760470802 139314069504 :=
  path (face J) hinv route12r9223 (by decide +kernel)

/-- Row (2,12), `t = 9314 + 59049z`: buyer `21975166738 + 139314069504z`. -/
def route12r9314 : Chain :=
  ⟨⟨21975166738, 139314069504⟩, 18,
    [⟨⟨4340773675, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨12194656363, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r9314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21975166738 139314069504 :=
  path (face J) hinv route12r9314 (by decide +kernel)

/-- Row (2,12), `t = 9322 + 59049z`: buyer `21994041106 + 139314069504z`. -/
def route12r9322 : Chain :=
  ⟨⟨21994041106, 139314069504⟩, 18,
    [⟨⟨5149039339, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨67882843, 429981696⟩, true, 16, 16⟩,
     ⟨⟨9153847963, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2288461771, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6102565147, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r9322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21994041106 139314069504 :=
  path (face J) hinv route12r9322 (by decide +kernel)

/-- Row (2,12), `t = 9365 + 59049z`: buyer `22095490834 + 139314069504z`. -/
def route12r9365 : Chain :=
  ⟨⟨22095490834, 139314069504⟩, 18,
    [⟨⟨484949044, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨6130713844, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r9365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22095490834 139314069504 :=
  path (face J) hinv route12r9365 (by decide +kernel)

/-- Row (2,12), `t = 9541 + 59049z`: buyer `22510726930 + 139314069504z`. -/
def route12r9541 : Chain :=
  ⟨⟨22510726930, 139314069504⟩, 18,
    [⟨⟨2635000498, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12491854219, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r9541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22510726930 139314069504 :=
  path (face J) hinv route12r9541 (by decide +kernel)

/-- Row (2,12), `t = 9547 + 59049z`: buyer `22524882706 + 139314069504z`. -/
def route12r9547 : Chain :=
  ⟨⟨22524882706, 139314069504⟩, 18,
    [⟨⟨741559924, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨6249854836, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r9547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22524882706 139314069504 :=
  path (face J) hinv route12r9547 (by decide +kernel)

/-- Row (2,12), `t = 9631 + 59049z`: buyer `22723063570 + 139314069504z`. -/
def route12r9631 : Chain :=
  ⟨⟨22723063570, 139314069504⟩, 18,
    [⟨⟨11969350354, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨295539499, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨12609685972, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r9631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22723063570 139314069504 :=
  path (face J) hinv route12r9631 (by decide +kernel)

/-- Row (2,12), `t = 9638 + 59049z`: buyer `22739578642 + 139314069504z`. -/
def route12r9638 : Chain :=
  ⟨⟨22739578642, 139314069504⟩, 18,
    [⟨⟨998170804, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨6309425332, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r9638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22739578642 139314069504 :=
  path (face J) hinv route12r9638 (by decide +kernel)

/-- Row (2,12), `t = 9820 + 59049z`: buyer `23168970514 + 139314069504z`. -/
def route12r9820 : Chain :=
  ⟨⟨23168970514, 139314069504⟩, 18,
    [⟨⟨19548818866, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨3051057844, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6428566324, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r9820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23168970514 139314069504 :=
  path (face J) hinv route12r9820 (by decide +kernel)

/-- Row (2,12), `t = 9995 + 59049z`: buyer `23581847314 + 139314069504z`. -/
def route12r9995 : Chain :=
  ⟨⟨23581847314, 139314069504⟩, 18,
    [⟨⟨14722031179, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9814687444, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13086249940, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r9995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23581847314 139314069504 :=
  path (face J) hinv route12r9995 (by decide +kernel)

/-- Row (2,12), `t = 10002 + 59049z`: buyer `23598362386 + 139314069504z`. -/
def route12r10002 : Chain :=
  ⟨⟨23598362386, 139314069504⟩, 18,
    [⟨⟨20976322123, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨6547707019, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6547707316, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23598362386 139314069504 :=
  path (face J) hinv route12r10002 (by decide +kernel)

/-- Row (2,12), `t = 10099 + 59049z`: buyer `23827214098 + 139314069504z`. -/
def route12r10099 : Chain :=
  ⟨⟨23827214098, 139314069504⟩, 18,
    [⟨⟨19833616603, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨464850379, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨826400692, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r10099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23827214098 139314069504 :=
  path (face J) hinv route12r10099 (by decide +kernel)

/-- Row (2,12), `t = 10186 + 59049z`: buyer `24032472850 + 139314069504z`. -/
def route12r10186 : Chain :=
  ⟨⟨24032472850, 139314069504⟩, 18,
    [⟨⟨6668157547, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5626257931, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨22505031730, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r10186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24032472850 139314069504 :=
  path (face J) hinv route12r10186 (by decide +kernel)

/-- Row (2,12), `t = 10234 + 59049z`: buyer `24145719058 + 139314069504z`. -/
def route12r10234 : Chain :=
  ⟨⟨24145719058, 139314069504⟩, 18,
    [⟨⟨8479155115, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨223571467, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨5024684539, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5652770068, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨6699579346, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r10234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24145719058 139314069504 :=
  path (face J) hinv route12r10234 (by decide +kernel)

/-- Row (2,12), `t = 10474 + 59049z`: buyer `24711950098 + 139314069504z`. -/
def route12r10474 : Chain :=
  ⟨⟨24711950098, 139314069504⟩, 18,
    [⟨⟨4881372859, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨13713376699, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r10474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24711950098 139314069504 :=
  path (face J) hinv route12r10474 (by decide +kernel)

/-- Row (2,12), `t = 10639 + 59049z`: buyer `25101233938 + 139314069504z`. -/
def route12r10639 : Chain :=
  ⟨⟨25101233938, 139314069504⟩, 18,
    [⟨⟨6964700788, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8814699442, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨2611762795, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r10639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25101233938 139314069504 :=
  path (face J) hinv route12r10639 (by decide +kernel)

/-- Row (2,12), `t = 10680 + 59049z`: buyer `25197965074 + 139314069504z`. -/
def route12r10680 : Chain :=
  ⟨⟨25197965074, 139314069504⟩, 18,
    [⟨⟨9954751627, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨2099830420, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨1494898804, 8264970432⟩, false, 6, 6⟩,
     ⟨⟨7466063707, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨1747885051, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7865482699, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5599547794, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r10680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25197965074 139314069504 :=
  path (face J) hinv route12r10680 (by decide +kernel)

/-- Row (2,12), `t = 10730 + 59049z`: buyer `25315929874 + 139314069504z`. -/
def route12r10730 : Chain :=
  ⟨⟨25315929874, 139314069504⟩, 18,
    [⟨⟨4445046667, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨1317050866, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨7024271284, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25315929874 139314069504 :=
  path (face J) hinv route12r10730 (by decide +kernel)

/-- Row (2,12), `t = 10780 + 59049z`: buyer `25433894674 + 139314069504z`. -/
def route12r10780 : Chain :=
  ⟨⟨25433894674, 139314069504⟩, 18,
    [⟨⟨7057002322, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r10780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25433894674 139314069504 :=
  path (face J) hinv route12r10780 (by decide +kernel)

/-- Row (2,12), `t = 10896 + 59049z`: buyer `25707573010 + 139314069504z`. -/
def route12r10896 : Chain :=
  ⟨⟨25707573010, 139314069504⟩, 18,
    [⟨⟨714099250, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨14265876763, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3385359307, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨25105051, 136048896⟩, true, 8, 8⟩,
     ⟨⟨5712794002, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r10896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25707573010 139314069504 :=
  path (face J) hinv route12r10896 (by decide +kernel)

/-- Row (2,12), `t = 10963 + 59049z`: buyer `25865645842 + 139314069504z`. -/
def route12r10963 : Chain :=
  ⟨⟨25865645842, 139314069504⟩, 18,
    [⟨⟨9083134891, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1009237195, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1703087794, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨7176797938, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25865645842 139314069504 :=
  path (face J) hinv route12r10963 (by decide +kernel)

/-- Row (2,12), `t = 11029 + 59049z`: buyer `26021359378 + 139314069504z`. -/
def route12r11029 : Chain :=
  ⟨⟨26021359378, 139314069504⟩, 18,
    [⟨⟨6853362139, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨21660008212, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3610001458, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6091877458, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r11029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26021359378 139314069504 :=
  path (face J) hinv route12r11029 (by decide +kernel)

/-- Row (2,12), `t = 11506 + 59049z`: buyer `27146743570 + 139314069504z`. -/
def route12r11506 : Chain :=
  ⟨⟨27146743570, 139314069504⟩, 18,
    [⟨⟨7532257051, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27146743570 139314069504 :=
  path (face J) hinv route12r11506 (by decide +kernel)

/-- Row (2,12), `t = 11611 + 59049z`: buyer `27394469650 + 139314069504z`. -/
def route12r11611 : Chain :=
  ⟨⟨27394469650, 139314069504⟩, 18,
    [⟨⟨23114083762, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨19240011595, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2850372091, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨475061995, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨15201984475, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r11611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27394469650 139314069504 :=
  path (face J) hinv route12r11611 (by decide +kernel)

/-- Row (2,12), `t = 12205 + 59049z`: buyer `28795891474 + 139314069504z`. -/
def route12r12205 : Chain :=
  ⟨⟨28795891474, 139314069504⟩, 18,
    [⟨⟨7584103099, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨23969511028, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3370712491, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3994918507, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r12205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28795891474 139314069504 :=
  path (face J) hinv route12r12205 (by decide +kernel)

/-- Row (2,12), `t = 12340 + 59049z`: buyer `29114396434 + 139314069504z`. -/
def route12r12340 : Chain :=
  ⟨⟨29114396434, 139314069504⟩, 18,
    [⟨⟨24565271986, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨20447971147, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨16156421650, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r12340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29114396434 139314069504 :=
  path (face J) hinv route12r12340 (by decide +kernel)

/-- Row (2,12), `t = 12542 + 59049z`: buyer `29590974226 + 139314069504z`. -/
def route12r12542 : Chain :=
  ⟨⟨29590974226, 139314069504⟩, 18,
    [⟨⟨16420888468, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨27710249419, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨384864562, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨6927562324, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r12542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29590974226 139314069504 :=
  path (face J) hinv route12r12542 (by decide +kernel)

/-- Row (2,12), `t = 12679 + 59049z`: buyer `29914197778 + 139314069504z`. -/
def route12r12679 : Chain :=
  ⟨⟨29914197778, 139314069504⟩, 18,
    [⟨⟨3939318226, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9337643218, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16600254580, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r12679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29914197778 139314069504 :=
  path (face J) hinv route12r12679 (by decide +kernel)

/-- Row (2,12), `t = 12770 + 59049z`: buyer `30128893714 + 139314069504z`. -/
def route12r12770 : Chain :=
  ⟨⟨30128893714, 139314069504⟩, 18,
    [⟨⟨6269773339, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨587791243, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨16719395572, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r12770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30128893714 139314069504 :=
  path (face J) hinv route12r12770 (by decide +kernel)

/-- Row (2,12), `t = 12862 + 59049z`: buyer `30345948946 + 139314069504z`. -/
def route12r12862 : Chain :=
  ⟨⟨30345948946, 139314069504⟩, 18,
    [⟨⟨16839845803, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r12862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30345948946 139314069504 :=
  path (face J) hinv route12r12862 (by decide +kernel)

/-- Row (2,12), `t = 12886 + 59049z`: buyer `30402572050 + 139314069504z`. -/
def route12r12886 : Chain :=
  ⟨⟨30402572050, 139314069504⟩, 18,
    [⟨⟨16871267602, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r12886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30402572050 139314069504 :=
  path (face J) hinv route12r12886 (by decide +kernel)

/-- Row (2,12), `t = 13114 + 59049z`: buyer `30940491538 + 139314069504z`. -/
def route12r13114 : Chain :=
  ⟨⟨30940491538, 139314069504⟩, 18,
    [⟨⟨8148936043, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨30215323, 136048896⟩, false, 8, 8⟩,
     ⟨⟨12877330708, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10865248075, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨17169774706, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r13114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30940491538 139314069504 :=
  path (face J) hinv route12r13114 (by decide +kernel)

/-- Row (2,12), `t = 13134 + 59049z`: buyer `30987677458 + 139314069504z`. -/
def route12r13134 : Chain :=
  ⟨⟨30987677458, 139314069504⟩, 18,
    [⟨⟨7254545428, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨17195959540, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r13134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30987677458 139314069504 :=
  path (face J) hinv route12r13134 (by decide +kernel)

/-- Row (2,12), `t = 13387 + 59049z`: buyer `31584579346 + 139314069504z`. -/
def route12r13387 : Chain :=
  ⟨⟨31584579346, 139314069504⟩, 18,
    [⟨⟨26649488818, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨4381799419, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17527197682, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r13387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31584579346 139314069504 :=
  path (face J) hinv route12r13387 (by decide +kernel)

/-- Row (2,12), `t = 13478 + 59049z`: buyer `31799275282 + 139314069504z`. -/
def route12r13478 : Chain :=
  ⟨⟨31799275282, 139314069504⟩, 18,
    [⟨⟨26830638514, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨14889098251, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨697926475, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨785167291, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨17646338674, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r13478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31799275282 139314069504 :=
  path (face J) hinv route12r13478 (by decide +kernel)

/-- Row (2,12), `t = 13771 + 59049z`: buyer `32490549010 + 139314069504z`. -/
def route12r13771 : Chain :=
  ⟨⟨32490549010, 139314069504⟩, 18,
    [⟨⟨18029946484, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2535461227, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6761229931, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r13771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32490549010 139314069504 :=
  path (face J) hinv route12r13771 (by decide +kernel)

/-- Row (2,12), `t = 13798 + 59049z`: buyer `32554250002 + 139314069504z`. -/
def route12r13798 : Chain :=
  ⟨⟨32554250002, 139314069504⟩, 18,
    [⟨⟨22863890260, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨10161729172, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨25119019, 107495424⟩, true, 14, 14⟩,
     ⟨⟨18065296018, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2540432251, 10871635968⟩, false, 27, 27⟩], 18⟩

theorem row12r13798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32554250002 139314069504 :=
  path (face J) hinv route12r13798 (by decide +kernel)

/-- Row (2,12), `t = 13912 + 59049z`: buyer `32823209746 + 139314069504z`. -/
def route12r13912 : Chain :=
  ⟨⟨32823209746, 139314069504⟩, 18,
    [⟨⟨9725395474, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨9107274772, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4553637364, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨30737052379, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r13912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32823209746 139314069504 :=
  path (face J) hinv route12r13912 (by decide +kernel)

/-- Row (2,12), `t = 14508 + 59049z`: buyer `34229350162 + 139314069504z`. -/
def route12r14508 : Chain :=
  ⟨⟨34229350162, 139314069504⟩, 18,
    [⟨⟨9497428795, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1780767883, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨24040366642, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r14508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34229350162 139314069504 :=
  path (face J) hinv route12r14508 (by decide +kernel)

/-- Row (2,12), `t = 14776 + 59049z`: buyer `34861641490 + 139314069504z`. -/
def route12r14776 : Chain :=
  ⟨⟨34861641490, 139314069504⟩, 18,
    [⟨⟨9181666891, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3060555643, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨4836433483, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨19345734514, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨21763951156, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r14776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34861641490 139314069504 :=
  path (face J) hinv route12r14776 (by decide +kernel)

/-- Row (2,12), `t = 15046 + 59049z`: buyer `35498651410 + 139314069504z`. -/
def route12r15046 : Chain :=
  ⟨⟨35498651410, 139314069504⟩, 18,
    [⟨⟨2462403700, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22161633202, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨19699229611, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r15046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35498651410 139314069504 :=
  path (face J) hinv route12r15046 (by decide +kernel)

/-- Row (2,12), `t = 15202 + 59049z`: buyer `35866701586 + 139314069504z`. -/
def route12r15202 : Chain :=
  ⟨⟨35866701586, 139314069504⟩, 18,
    [⟨⟨22391405227, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨14927602996, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1180796779, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨4975867828, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r15202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35866701586 139314069504 :=
  path (face J) hinv route12r15202 (by decide +kernel)

/-- Row (2,12), `t = 15370 + 59049z`: buyer `36263063314 + 139314069504z`. -/
def route12r15370 : Chain :=
  ⟨⟨36263063314, 139314069504⟩, 18,
    [⟨⟨10744611346, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨10061711947, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19101531538, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨10061711956, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r15370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36263063314 139314069504 :=
  path (face J) hinv route12r15370 (by decide +kernel)

/-- Row (2,12), `t = 15818 + 59049z`: buyer `37320027922 + 139314069504z`. -/
def route12r15818 : Chain :=
  ⟨⟨37320027922, 139314069504⟩, 18,
    [⟨⟨2457285787, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨8293339531, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨1749376306, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨10354982059, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20709964180, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r15818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37320027922 139314069504 :=
  path (face J) hinv route12r15818 (by decide +kernel)

/-- Row (2,12), `t = 15850 + 59049z`: buyer `37395525394 + 139314069504z`. -/
def route12r15850 : Chain :=
  ⟨⟨37395525394, 139314069504⟩, 18,
    [⟨⟨15563894932, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨5187964978, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r15850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37395525394 139314069504 :=
  path (face J) hinv route12r15850 (by decide +kernel)

/-- Row (2,12), `t = 15966 + 59049z`: buyer `37669203730 + 139314069504z`. -/
def route12r15966 : Chain :=
  ⟨⟨37669203730, 139314069504⟩, 18,
    [⟨⟨10451865970, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20903731732, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3919449691, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨26456285746, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r15966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37669203730 139314069504 :=
  path (face J) hinv route12r15966 (by decide +kernel)

/-- Row (2,12), `t = 15967 + 59049z`: buyer `37671563026 + 139314069504z`. -/
def route12r15967 : Chain :=
  ⟨⟨37671563026, 139314069504⟩, 18,
    [⟨⟨31785381298, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨9921728530, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨20905040818, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10452520594, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r15967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37671563026 139314069504 :=
  path (face J) hinv route12r15967 (by decide +kernel)

/-- Row (2,12), `t = 16099 + 59049z`: buyer `37982990098 + 139314069504z`. -/
def route12r16099 : Chain :=
  ⟨⟨37982990098, 139314069504⟩, 18,
    [⟨⟨10538930539, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13338334027, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨10003750516, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨2964074203, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨35568890587, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r16099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37982990098 139314069504 :=
  path (face J) hinv route12r16099 (by decide +kernel)

/-- Row (2,12), `t = 16162 + 59049z`: buyer `38131625746 + 139314069504z`. -/
def route12r16162 : Chain :=
  ⟨⟨38131625746, 139314069504⟩, 18,
    [⟨⟨5649129739, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨21160343314, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r16162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38131625746 139314069504 :=
  path (face J) hinv route12r16162 (by decide +kernel)

/-- Row (2,12), `t = 16253 + 59049z`: buyer `38346321682 + 139314069504z`. -/
def route12r16253 : Chain :=
  ⟨⟨38346321682, 139314069504⟩, 18,
    [⟨⟨7979806612, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨21279484306, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r16253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38346321682 139314069504 :=
  path (face J) hinv route12r16253 (by decide +kernel)

/-- Row (2,12), `t = 16331 + 59049z`: buyer `38530346770 + 139314069504z`. -/
def route12r16331 : Chain :=
  ⟨⟨38530346770, 139314069504⟩, 18,
    [⟨⟨3805466347, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨15221865394, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10690802578, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r16331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38530346770 139314069504 :=
  path (face J) hinv route12r16331 (by decide +kernel)

/-- Row (2,12), `t = 16513 + 59049z`: buyer `38959738642 + 139314069504z`. -/
def route12r16513 : Chain :=
  ⟨⟨38959738642, 139314069504⟩, 18,
    [⟨⟨23087252530, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨675621451, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5771813140, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨10809943570, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r16513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38959738642 139314069504 :=
  path (face J) hinv route12r16513 (by decide +kernel)

/-- Row (2,12), `t = 16526 + 59049z`: buyer `38990409490 + 139314069504z`. -/
def route12r16526 : Chain :=
  ⟨⟨38990409490, 139314069504⟩, 18,
    [⟨⟨20538158068, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨27384210802, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨5134539538, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨3084202324, 11019960576⟩, true, 8, 8⟩,
     ⟨⟨338076667, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨21636907282, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r16526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38990409490 139314069504 :=
  path (face J) hinv route12r16526 (by decide +kernel)

/-- Row (2,12), `t = 16617 + 59049z`: buyer `39205105426 + 139314069504z`. -/
def route12r16617 : Chain :=
  ⟨⟨39205105426, 139314069504⟩, 18,
    [⟨⟨34848982603, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨2719506034, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1290703060, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨21756048274, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r16617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39205105426 139314069504 :=
  path (face J) hinv route12r16617 (by decide +kernel)

/-- Row (2,12), `t = 16708 + 59049z`: buyer `39419801362 + 139314069504z`. -/
def route12r16708 : Chain :=
  ⟨⟨39419801362, 139314069504⟩, 18,
    [⟨⟨27685786411, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨12304794043, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10382169970, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨21875189266, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r16708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39419801362 139314069504 :=
  path (face J) hinv route12r16708 (by decide +kernel)

/-- Row (2,12), `t = 16955 + 59049z`: buyer `40002547474 + 139314069504z`. -/
def route12r16955 : Chain :=
  ⟨⟨40002547474, 139314069504⟩, 18,
    [⟨⟨3559797010, 12397455648⟩, false, 5, 5⟩,
     ⟨⟨22198571956, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2341255636, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨10535650363, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r16955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40002547474 139314069504 :=
  path (face J) hinv route12r16955 (by decide +kernel)

/-- Row (2,12), `t = 17033 + 59049z`: buyer `40186572562 + 139314069504z`. -/
def route12r17033 : Chain :=
  ⟨⟨40186572562, 139314069504⟩, 18,
    [⟨⟨2646029467, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨8930349451, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨28224314299, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨10584117883, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5575173202, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r17033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40186572562 139314069504 :=
  path (face J) hinv route12r17033 (by decide +kernel)

/-- Row (2,12), `t = 17329 + 59049z`: buyer `40884924178 + 139314069504z`. -/
def route12r17329 : Chain :=
  ⟨⟨40884924178, 139314069504⟩, 18,
    [⟨⟨34496654770, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨21536091739, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨17248327435, 58773123072⟩, true, 12, 12⟩,
     ⟨⟨38286385435, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨12114051643, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨11344114171, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r17329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40884924178 139314069504 :=
  path (face J) hinv route12r17329 (by decide +kernel)

/-- Row (2,12), `t = 17548 + 59049z`: buyer `41401610002 + 139314069504z`. -/
def route12r17548 : Chain :=
  ⟨⟨41401610002, 139314069504⟩, 18,
    [⟨⟨14538836980, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨22974952267, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r17548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41401610002 139314069504 :=
  path (face J) hinv route12r17548 (by decide +kernel)

/-- Row (2,12), `t = 17821 + 59049z`: buyer `42045697810 + 139314069504z`. -/
def route12r17821 : Chain :=
  ⟨⟨42045697810, 139314069504⟩, 18,
    [⟨⟨35476057522, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨17499281428, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨17499281554, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨2187410194, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨23332375252, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨23332375243, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r17821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42045697810 139314069504 :=
  path (face J) hinv route12r17821 (by decide +kernel)

/-- Row (2,12), `t = 18094 + 59049z`: buyer `42689785618 + 139314069504z`. -/
def route12r18094 : Chain :=
  ⟨⟨42689785618, 139314069504⟩, 18,
    [⟨⟨3331377874, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨23689798219, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r18094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42689785618 139314069504 :=
  path (face J) hinv route12r18094 (by decide +kernel)

/-- Row (2,12), `t = 18118 + 59049z`: buyer `42746408722 + 139314069504z`. -/
def route12r18118 : Chain :=
  ⟨⟨42746408722, 139314069504⟩, 18,
    [⟨⟨36067282354, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨5930305003, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r18118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42746408722 139314069504 :=
  path (face J) hinv route12r18118 (by decide +kernel)

/-- Row (2,12), `t = 18664 + 59049z`: buyer `44034584338 + 139314069504z`. -/
def route12r18664 : Chain :=
  ⟨⟨44034584338, 139314069504⟩, 18,
    [⟨⟨11597585995, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15463448011, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15463448020, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨24436065970, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r18664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44034584338 139314069504 :=
  path (face J) hinv route12r18664 (by decide +kernel)

/-- Row (2,12), `t = 18685 + 59049z`: buyer `44084129554 + 139314069504z`. -/
def route12r18685 : Chain :=
  ⟨⟨44084129554, 139314069504⟩, 18,
    [⟨⟨24463560043, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r18685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44084129554 139314069504 :=
  path (face J) hinv route12r18685 (by decide +kernel)

/-- Row (2,12), `t = 18799 + 59049z`: buyer `44353089298 + 139314069504z`. -/
def route12r18799 : Chain :=
  ⟨⟨44353089298, 139314069504⟩, 18,
    [⟨⟨24612813595, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r18799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44353089298 139314069504 :=
  path (face J) hinv route12r18799 (by decide +kernel)

/-- Row (2,12), `t = 18866 + 59049z`: buyer `44511162130 + 139314069504z`. -/
def route12r18866 : Chain :=
  ⟨⟨44511162130, 139314069504⟩, 18,
    [⟨⟨651283579, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨38638162, 120932352⟩, false, 11, 11⟩,
     ⟨⟨24700532788, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r18866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44511162130 139314069504 :=
  path (face J) hinv route12r18866 (by decide +kernel)

/-- Row (2,12), `t = 18910 + 59049z`: buyer `44614971154 + 139314069504z`. -/
def route12r18910 : Chain :=
  ⟨⟨44614971154, 139314069504⟩, 18,
    [⟨⟨24758139412, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨61200235, 191102976⟩, true, 18, 18⟩,
     ⟨⟨37137209131, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r18910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44614971154 139314069504 :=
  path (face J) hinv route12r18910 (by decide +kernel)

/-- Row (2,12), `t = 18931 + 59049z`: buyer `44664516370 + 139314069504z`. -/
def route12r18931 : Chain :=
  ⟨⟨44664516370, 139314069504⟩, 18,
    [⟨⟨6196408372, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2323653076, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4647306187, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨27883837684, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r18931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44664516370 139314069504 :=
  path (face J) hinv route12r18931 (by decide +kernel)

/-- Row (2,12), `t = 18937 + 59049z`: buyer `44678672146 + 139314069504z`. -/
def route12r18937 : Chain :=
  ⟨⟨44678672146, 139314069504⟩, 18,
    [⟨⟨37697629618, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨10459753147, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨12396744370, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨23534444692, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨24793488946, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r18937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44678672146 139314069504 :=
  path (face J) hinv route12r18937 (by decide +kernel)

/-- Row (2,12), `t = 18957 + 59049z`: buyer `44725858066 + 139314069504z`. -/
def route12r18957 : Chain :=
  ⟨⟨44725858066, 139314069504⟩, 18,
    [⟨⟨39756318283, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨9307377451, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨245409355, 764411904⟩, true, 20, 20⟩,
     ⟨⟨24819673780, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r18957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44725858066 139314069504 :=
  path (face J) hinv route12r18957 (by decide +kernel)

/-- Row (2,12), `t = 19048 + 59049z`: buyer `44940554002 + 139314069504z`. -/
def route12r19048 : Chain :=
  ⟨⟨44940554002, 139314069504⟩, 18,
    [⟨⟨11836195291, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨97417243, 301989888⟩, true, 25, 25⟩,
     ⟨⟨24938814772, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44940554002 139314069504 :=
  path (face J) hinv route12r19048 (by decide +kernel)

/-- Row (2,12), `t = 19057 + 59049z`: buyer `44961787666 + 139314069504z`. -/
def route12r19057 : Chain :=
  ⟨⟨44961787666, 139314069504⟩, 18,
    [⟨⟨12475298971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2339118523, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨42104134036, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r19057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44961787666 139314069504 :=
  path (face J) hinv route12r19057 (by decide +kernel)

/-- Row (2,12), `t = 19147 + 59049z`: buyer `45174124306 + 139314069504z`. -/
def route12r19147 : Chain :=
  ⟨⟨45174124306, 139314069504⟩, 18,
    [⟨⟨12534214843, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3133553707, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15863615668, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r19147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45174124306 139314069504 :=
  path (face J) hinv route12r19147 (by decide +kernel)

/-- Row (2,12), `t = 19163 + 59049z`: buyer `45211873042 + 139314069504z`. -/
def route12r19163 : Chain :=
  ⟨⟨45211873042, 139314069504⟩, 18,
    [⟨⟨23815307611, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨25089377563, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r19163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45211873042 139314069504 :=
  path (face J) hinv route12r19163 (by decide +kernel)

/-- Row (2,12), `t = 19285 + 59049z`: buyer `45499707154 + 139314069504z`. -/
def route12r19285 : Chain :=
  ⟨⟨45499707154, 139314069504⟩, 18,
    [⟨⟨1775327698, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨12624552523, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r19285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45499707154 139314069504 :=
  path (face J) hinv route12r19285 (by decide +kernel)

/-- Row (2,12), `t = 19321 + 59049z`: buyer `45584641810 + 139314069504z`. -/
def route12r19321 : Chain :=
  ⟨⟨45584641810, 139314069504⟩, 18,
    [⟨⟨27013121074, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨6324059476, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨25296237748, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45584641810 139314069504 :=
  path (face J) hinv route12r19321 (by decide +kernel)

/-- Row (2,12), `t = 19436 + 59049z`: buyer `45855960850 + 139314069504z`. -/
def route12r19436 : Chain :=
  ⟨⟨45855960850, 139314069504⟩, 18,
    [⟨⟨25446800539, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45855960850 139314069504 :=
  path (face J) hinv route12r19436 (by decide +kernel)

/-- Row (2,12), `t = 19618 + 59049z`: buyer `46285352722 + 139314069504z`. -/
def route12r19618 : Chain :=
  ⟨⟨46285352722, 139314069504⟩, 18,
    [⟨⟨25685082523, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46285352722 139314069504 :=
  path (face J) hinv route12r19618 (by decide +kernel)

/-- Row (2,12), `t = 19709 + 59049z`: buyer `46500048658 + 139314069504z`. -/
def route12r19709 : Chain :=
  ⟨⟨46500048658, 139314069504⟩, 18,
    [⟨⟨25804223515, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46500048658 139314069504 :=
  path (face J) hinv route12r19709 (by decide +kernel)

/-- Row (2,12), `t = 19867 + 59049z`: buyer `46872817426 + 139314069504z`. -/
def route12r19867 : Chain :=
  ⟨⟨46872817426, 139314069504⟩, 18,
    [⟨⟨39548939698, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨26011083691, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1219269547, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨26011083700, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46872817426 139314069504 :=
  path (face J) hinv route12r19867 (by decide +kernel)

/-- Row (2,12), `t = 19891 + 59049z`: buyer `46929440530 + 139314069504z`. -/
def route12r19891 : Chain :=
  ⟨⟨46929440530, 139314069504⟩, 18,
    [⟨⟨26042505499, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46929440530 139314069504 :=
  path (face J) hinv route12r19891 (by decide +kernel)

/-- Row (2,12), `t = 19958 + 59049z`: buyer `47087513362 + 139314069504z`. -/
def route12r19958 : Chain :=
  ⟨⟨47087513362, 139314069504⟩, 18,
    [⟨⟨26130224683, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1162654651, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨26130224971, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26130224692, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r19958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47087513362 139314069504 :=
  path (face J) hinv route12r19958 (by decide +kernel)

/-- Row (2,12), `t = 20114 + 59049z`: buyer `47455563538 + 139314069504z`. -/
def route12r20114 : Chain :=
  ⟨⟨47455563538, 139314069504⟩, 18,
    [⟨⟨40040631730, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨6583616596, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13167233236, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10545680818, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨585871147, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨12498584635, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r20114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47455563538 139314069504 :=
  path (face J) hinv route12r20114 (by decide +kernel)

/-- Row (2,12), `t = 20125 + 59049z`: buyer `47481515794 + 139314069504z`. -/
def route12r20125 : Chain :=
  ⟨⟨47481515794, 139314069504⟩, 18,
    [⟨⟨6587217010, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨29642476555, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r20125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47481515794 139314069504 :=
  path (face J) hinv route12r20125 (by decide +kernel)

/-- Row (2,12), `t = 20242 + 59049z`: buyer `47757553426 + 139314069504z`. -/
def route12r20242 : Chain :=
  ⟨⟨47757553426, 139314069504⟩, 18,
    [⟨⟨13251024658, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11180552059, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r20242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47757553426 139314069504 :=
  path (face J) hinv route12r20242 (by decide +kernel)

/-- Row (2,12), `t = 20422 + 59049z`: buyer `48182226706 + 139314069504z`. -/
def route12r20422 : Chain :=
  ⟨⟨48182226706, 139314069504⟩, 18,
    [⟨⟨13368856411, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r20422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48182226706 139314069504 :=
  path (face J) hinv route12r20422 (by decide +kernel)

/-- Row (2,12), `t = 20786 + 59049z`: buyer `49041010450 + 139314069504z`. -/
def route12r20786 : Chain :=
  ⟨⟨49041010450, 139314069504⟩, 18,
    [⟨⟨4843556587, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨13607138395, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r20786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49041010450 139314069504 :=
  path (face J) hinv route12r20786 (by decide +kernel)

/-- Row (2,12), `t = 20791 + 59049z`: buyer `49052806930 + 139314069504z`. -/
def route12r20791 : Chain :=
  ⟨⟨49052806930, 139314069504⟩, 18,
    [⟨⟨30623425867, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨47903131, 136048896⟩, false, 8, 8⟩,
     ⟨⟨2551952107, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3402602875, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r20791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49052806930 139314069504 :=
  path (face J) hinv route12r20791 (by decide +kernel)

/-- Row (2,12), `t = 20869 + 59049z`: buyer `49236832018 + 139314069504z`. -/
def route12r20869 : Chain :=
  ⟨⟨49236832018, 139314069504⟩, 18,
    [⟨⟨41543577010, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨17290300402, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨27322943851, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r20869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49236832018 139314069504 :=
  path (face J) hinv route12r20869 (by decide +kernel)

/-- Row (2,12), `t = 20960 + 59049z`: buyer `49451527954 + 139314069504z`. -/
def route12r20960 : Chain :=
  ⟨⟨49451527954, 139314069504⟩, 18,
    [⟨⟨39072812212, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨27442084978, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨27442084843, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r20960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49451527954 139314069504 :=
  path (face J) hinv route12r20960 (by decide +kernel)

/-- Row (2,12), `t = 21059 + 59049z`: buyer `49685098258 + 139314069504z`. -/
def route12r21059 : Chain :=
  ⟨⟨49685098258, 139314069504⟩, 18,
    [⟨⟨13785849883, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r21059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49685098258 139314069504 :=
  path (face J) hinv route12r21059 (by decide +kernel)

/-- Row (2,12), `t = 21193 + 59049z`: buyer `50001243922 + 139314069504z`. -/
def route12r21193 : Chain :=
  ⟨⟨50001243922, 139314069504⟩, 18,
    [⟨⟨13873569067, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨975485323, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨35117472052, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨13873569076, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r21193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50001243922 139314069504 :=
  path (face J) hinv route12r21193 (by decide +kernel)

/-- Row (2,12), `t = 21241 + 59049z`: buyer `50114490130 + 139314069504z`. -/
def route12r21241 : Chain :=
  ⟨⟨50114490130, 139314069504⟩, 18,
    [⟨⟨46929344203, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨13904990875, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r21241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50114490130 139314069504 :=
  path (face J) hinv route12r21241 (by decide +kernel)

/-- Row (2,12), `t = 21334 + 59049z`: buyer `50333904658 + 139314069504z`. -/
def route12r21334 : Chain :=
  ⟨⟨50333904658, 139314069504⟩, 18,
    [⟨⟨42469232050, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨13965870610, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨736481458, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨17675554996, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r21334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50333904658 139314069504 :=
  path (face J) hinv route12r21334 (by decide +kernel)

/-- Row (2,12), `t = 21394 + 59049z`: buyer `50475462418 + 139314069504z`. -/
def route12r21394 : Chain :=
  ⟨⟨50475462418, 139314069504⟩, 18,
    [⟨⟨7002573931, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5908421755, 16307453952⟩, false, 26, 26⟩], 18⟩

theorem row12r21394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50475462418 139314069504 :=
  path (face J) hinv route12r21394 (by decide +kernel)

/-- Row (2,12), `t = 21415 + 59049z`: buyer `50525007634 + 139314069504z`. -/
def route12r21415 : Chain :=
  ⟨⟨50525007634, 139314069504⟩, 18,
    [⟨⟨23656885147, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨28037789803, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r21415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50525007634 139314069504 :=
  path (face J) hinv route12r21415 (by decide +kernel)

/-- Row (2,12), `t = 21423 + 59049z`: buyer `50543882002 + 139314069504z`. -/
def route12r21423 : Chain :=
  ⟨⟨50543882002, 139314069504⟩, 18,
    [⟨⟨44927895115, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨14024131867, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r21423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50543882002 139314069504 :=
  path (face J) hinv route12r21423 (by decide +kernel)

/-- Row (2,12), `t = 21466 + 59049z`: buyer `50645331730 + 139314069504z`. -/
def route12r21466 : Chain :=
  ⟨⟨50645331730, 139314069504⟩, 18,
    [⟨⟨42731998642, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨47426446891, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨21078420850, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10539210484, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3952203931, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14052280564, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r21466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50645331730 139314069504 :=
  path (face J) hinv route12r21466 (by decide +kernel)

/-- Row (2,12), `t = 21557 + 59049z`: buyer `50860027666 + 139314069504z`. -/
def route12r21557 : Chain :=
  ⟨⟨50860027666, 139314069504⟩, 18,
    [⟨⟨23813748658, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨440995348, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨14111851060, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r21557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50860027666 139314069504 :=
  path (face J) hinv route12r21557 (by decide +kernel)

/-- Row (2,12), `t = 21648 + 59049z`: buyer `51074723602 + 139314069504z`. -/
def route12r21648 : Chain :=
  ⟨⟨51074723602, 139314069504⟩, 18,
    [⟨⟨45399754315, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨498214027, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨14171421556, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r21648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51074723602 139314069504 :=
  path (face J) hinv route12r21648 (by decide +kernel)

/-- Row (2,12), `t = 21739 + 59049z`: buyer `51289419538 + 139314069504z`. -/
def route12r21739 : Chain :=
  ⟨⟨51289419538, 139314069504⟩, 18,
    [⟨⟨18011099314, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1778874004, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨14230992052, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r21739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51289419538 139314069504 :=
  path (face J) hinv route12r21739 (by decide +kernel)

/-- Row (2,12), `t = 21790 + 59049z`: buyer `51409743634 + 139314069504z`. -/
def route12r21790 : Chain :=
  ⟨⟨51409743634, 139314069504⟩, 18,
    [⟨⟨48142274779, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨18053353108, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨14264377714, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r21790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51409743634 139314069504 :=
  path (face J) hinv route12r21790 (by decide +kernel)

/-- Row (2,12), `t = 21962 + 59049z`: buyer `51815542546 + 139314069504z`. -/
def route12r21962 : Chain :=
  ⟨⟨51815542546, 139314069504⟩, 18,
    [⟨⟨3594243124, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4442347, 11943936⟩, false, 14, 14⟩,
     ⟨⟨6065285140, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨21565458802, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨36391711636, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r21962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51815542546 139314069504 :=
  path (face J) hinv route12r21962 (by decide +kernel)

/-- Row (2,12), `t = 22005 + 59049z`: buyer `51916992274 + 139314069504z`. -/
def route12r22005 : Chain :=
  ⟨⟨51916992274, 139314069504⟩, 18,
    [⟨⟨28810242379, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3038580244, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨12154321108, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨28810242388, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51916992274 139314069504 :=
  path (face J) hinv route12r22005 (by decide +kernel)

/-- Row (2,12), `t = 22060 + 59049z`: buyer `52046753554 + 139314069504z`. -/
def route12r22060 : Chain :=
  ⟨⟨52046753554, 139314069504⟩, 18,
    [⟨⟨43914448306, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨16246266004, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10830844018, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨14441125339, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r22060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52046753554 139314069504 :=
  path (face J) hinv route12r22060 (by decide +kernel)

/-- Row (2,12), `t = 22096 + 59049z`: buyer `52131688210 + 139314069504z`. -/
def route12r22096 : Chain :=
  ⟨⟨52131688210, 139314069504⟩, 18,
    [⟨⟨36613750843, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨12204583444, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨18306875467, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨28929383380, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52131688210 139314069504 :=
  path (face J) hinv route12r22096 (by decide +kernel)

/-- Row (2,12), `t = 22187 + 59049z`: buyer `52346384146 + 139314069504z`. -/
def route12r22187 : Chain :=
  ⟨⟨52346384146, 139314069504⟩, 18,
    [⟨⟨29048524363, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45439570, 120932352⟩, false, 11, 11⟩,
     ⟨⟨29048524372, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52346384146 139314069504 :=
  path (face J) hinv route12r22187 (by decide +kernel)

/-- Row (2,12), `t = 22336 + 59049z`: buyer `52697919250 + 139314069504z`. -/
def route12r22336 : Chain :=
  ⟨⟨52697919250, 139314069504⟩, 18,
    [⟨⟨49348577323, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨26348959666, 69657034752⟩, false, 17, 17⟩,
     ⟨⟨37011433051, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨14621800690, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r22336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52697919250 139314069504 :=
  path (face J) hinv route12r22336 (by decide +kernel)

/-- Row (2,12), `t = 22393 + 59049z`: buyer `52832399122 + 139314069504z`. -/
def route12r22393 : Chain :=
  ⟨⟨52832399122, 139314069504⟩, 18,
    [⟨⟨29318228146, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨916194610, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨29318228155, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52832399122 139314069504 :=
  path (face J) hinv route12r22393 (by decide +kernel)

/-- Row (2,12), `t = 22429 + 59049z`: buyer `52917333778 + 139314069504z`. -/
def route12r22429 : Chain :=
  ⟨⟨52917333778, 139314069504⟩, 18,
    [⟨⟨33036030964, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨14682680434, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨37165534642, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨12388511611, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r22429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52917333778 139314069504 :=
  path (face J) hinv route12r22429 (by decide +kernel)

/-- Row (2,12), `t = 22606 + 59049z`: buyer `53334929170 + 139314069504z`. -/
def route12r22606 : Chain :=
  ⟨⟨53334929170, 139314069504⟩, 18,
    [⟨⟨15802941970, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨44395644916, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨16648366834, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨22500673291, 58773123072⟩, true, 12, 12⟩,
     ⟨⟨31605884020, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨8324183314, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨52084891, 136048896⟩, true, 8, 8⟩,
     ⟨⟨14798548315, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r22606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53334929170 139314069504 :=
  path (face J) hinv route12r22606 (by decide +kernel)

/-- Row (2,12), `t = 22666 + 59049z`: buyer `53476486930 + 139314069504z`. -/
def route12r22666 : Chain :=
  ⟨⟨53476486930, 139314069504⟩, 18,
    [⟨⟨5281628338, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨29675651131, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53476486930 139314069504 :=
  path (face J) hinv route12r22666 (by decide +kernel)

/-- Row (2,12), `t = 22757 + 59049z`: buyer `53691182866 + 139314069504z`. -/
def route12r22757 : Chain :=
  ⟨⟨53691182866, 139314069504⟩, 18,
    [⟨⟨7448698027, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14897396107, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨248570290, 644972544⟩, false, 15, 15⟩,
     ⟨⟨29794792123, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53691182866 139314069504 :=
  path (face J) hinv route12r22757 (by decide +kernel)

/-- Row (2,12), `t = 22787 + 59049z`: buyer `53761961746 + 139314069504z`. -/
def route12r22787 : Chain :=
  ⟨⟨53761961746, 139314069504⟩, 18,
    [⟨⟨45361655218, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨14917034683, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14159529019, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r22787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53761961746 139314069504 :=
  path (face J) hinv route12r22787 (by decide +kernel)

/-- Row (2,12), `t = 22825 + 59049z`: buyer `53851614994 + 139314069504z`. -/
def route12r22825 : Chain :=
  ⟨⟨53851614994, 139314069504⟩, 18,
    [⟨⟨9455427595, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨29883820555, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r22825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53851614994 139314069504 :=
  path (face J) hinv route12r22825 (by decide +kernel)

/-- Row (2,12), `t = 22879 + 59049z`: buyer `53979016978 + 139314069504z`. -/
def route12r22879 : Chain :=
  ⟨⟨53979016978, 139314069504⟩, 18,
    [⟨⟨50548251826, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨14977259803, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r22879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53979016978 139314069504 :=
  path (face J) hinv route12r22879 (by decide +kernel)

/-- Row (2,12), `t = 23189 + 59049z`: buyer `54710398738 + 139314069504z`. -/
def route12r23189 : Chain :=
  ⟨⟨54710398738, 139314069504⟩, 18,
    [⟨⟨15180192244, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨30360384523, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r23189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54710398738 139314069504 :=
  path (face J) hinv route12r23189 (by decide +kernel)

/-- Row (2,12), `t = 23759 + 59049z`: buyer `56055197458 + 139314069504z`. -/
def route12r23759 : Chain :=
  ⟨⟨56055197458, 139314069504⟩, 18,
    [⟨⟨47296572850, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨7776663067, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14763508795, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r23759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56055197458 139314069504 :=
  path (face J) hinv route12r23759 (by decide +kernel)

/-- Row (2,12), `t = 23802 + 59049z`: buyer `56156647186 + 139314069504z`. -/
def route12r23802 : Chain :=
  ⟨⟨56156647186, 139314069504⟩, 18,
    [⟨⟨22185342091, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨15581474875, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13146869458, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨12479254930, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r23802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56156647186 139314069504 :=
  path (face J) hinv route12r23802 (by decide +kernel)

/-- Row (2,12), `t = 24007 + 59049z`: buyer `56640302866 + 139314069504z`. -/
def route12r24007 : Chain :=
  ⟨⟨56640302866, 139314069504⟩, 18,
    [⟨⟨31431344203, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23573508274, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨35360262235, 86973087744⟩, true, 30, 30⟩], 18⟩

theorem row12r24007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56640302866 139314069504 :=
  path (face J) hinv route12r24007 (by decide +kernel)

/-- Row (2,12), `t = 24325 + 59049z`: buyer `57390558994 + 139314069504z`. -/
def route12r24325 : Chain :=
  ⟨⟨57390558994, 139314069504⟩, 18,
    [⟨⟨11336406715, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7961920651, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1594182196, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨5038402987, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨31847683060, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r24325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57390558994 139314069504 :=
  path (face J) hinv route12r24325 (by decide +kernel)

/-- Row (2,12), `t = 24338 + 59049z`: buyer `57421229842 + 139314069504z`. -/
def route12r24338 : Chain :=
  ⟨⟨57421229842, 139314069504⟩, 18,
    [⟨⟨3983087899, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6721460596, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨420091282, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1680365332, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨47797054804, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r24338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57421229842 139314069504 :=
  path (face J) hinv route12r24338 (by decide +kernel)

/-- Row (2,12), `t = 24745 + 59049z`: buyer `58381463314 + 139314069504z`. -/
def route12r24745 : Chain :=
  ⟨⟨58381463314, 139314069504⟩, 18,
    [⟨⟨4555907515, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨12149086708, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨16198782283, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18223630066, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r24745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58381463314 139314069504 :=
  path (face J) hinv route12r24745 (by decide +kernel)

/-- Row (2,12), `t = 24760 + 59049z`: buyer `58416852754 + 139314069504z`. -/
def route12r24760 : Chain :=
  ⟨⟨58416852754, 139314069504⟩, 18,
    [⟨⟨49289219506, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨8104300795, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r24760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58416852754 139314069504 :=
  path (face J) hinv route12r24760 (by decide +kernel)

/-- Row (2,12), `t = 24874 + 59049z`: buyer `58685812498 + 139314069504z`. -/
def route12r24874 : Chain :=
  ⟨⟨58685812498, 139314069504⟩, 18,
    [⟨⟨18318631915, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨57310363, 136048896⟩, false, 8, 8⟩,
     ⟨⟨6869486836, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨16980850, 40310784⟩, true, 11, 11⟩,
     ⟨⟨4070807092, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r24874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58685812498 139314069504 :=
  path (face J) hinv route12r24874 (by decide +kernel)

/-- Row (2,12), `t = 24985 + 59049z`: buyer `58947694354 + 139314069504z`. -/
def route12r24985 : Chain :=
  ⟨⟨58947694354, 139314069504⟩, 18,
    [⟨⟨49737117106, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨32711782555, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨31050637426, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨9200188747, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨18400377691, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r24985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58947694354 139314069504 :=
  path (face J) hinv route12r24985 (by decide +kernel)

/-- Row (2,12), `t = 25124 + 59049z`: buyer `59275636498 + 139314069504z`. -/
def route12r25124 : Chain :=
  ⟨⟨59275636498, 139314069504⟩, 18,
    [⟨⟨20815587028, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨32893767154, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r25124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59275636498 139314069504 :=
  path (face J) hinv route12r25124 (by decide +kernel)

/-- Row (2,12), `t = 25259 + 59049z`: buyer `59594141458 + 139314069504z`. -/
def route12r25259 : Chain :=
  ⟨⟨59594141458, 139314069504⟩, 18,
    [⟨⟨33070514779, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r25259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59594141458 139314069504 :=
  path (face J) hinv route12r25259 (by decide +kernel)

/-- Row (2,12), `t = 25381 + 59049z`: buyer `59881975570 + 139314069504z`. -/
def route12r25381 : Chain :=
  ⟨⟨59881975570, 139314069504⟩, 18,
    [⟨⟨50525416882, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨37384022539, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16615121131, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r25381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59881975570 139314069504 :=
  path (face J) hinv route12r25381 (by decide +kernel)

/-- Row (2,12), `t = 25441 + 59049z`: buyer `60023533330 + 139314069504z`. -/
def route12r25441 : Chain :=
  ⟨⟨60023533330, 139314069504⟩, 18,
    [⟨⟨33308796763, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r25441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60023533330 139314069504 :=
  path (face J) hinv route12r25441 (by decide +kernel)

/-- Row (2,12), `t = 25579 + 59049z`: buyer `60349116178 + 139314069504z`. -/
def route12r25579 : Chain :=
  ⟨⟨60349116178, 139314069504⟩, 18,
    [⟨⟨31788834859, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨8372368027, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r25579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60349116178 139314069504 :=
  path (face J) hinv route12r25579 (by decide +kernel)

/-- Row (2,12), `t = 25670 + 59049z`: buyer `60563812114 + 139314069504z`. -/
def route12r25670 : Chain :=
  ⟨⟨60563812114, 139314069504⟩, 18,
    [⟨⟨21267950482, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨33608613106, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r25670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60563812114 139314069504 :=
  path (face J) hinv route12r25670 (by decide +kernel)

/-- Row (2,12), `t = 25745 + 59049z`: buyer `60740759314 + 139314069504z`. -/
def route12r25745 : Chain :=
  ⟨⟨60740759314, 139314069504⟩, 18,
    [⟨⟨51250015666, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨37920157003, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16853403115, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r25745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60740759314 139314069504 :=
  path (face J) hinv route12r25745 (by decide +kernel)

/-- Row (2,12), `t = 25765 + 59049z`: buyer `60787945234 + 139314069504z`. -/
def route12r25765 : Chain :=
  ⟨⟨60787945234, 139314069504⟩, 18,
    [⟨⟨18011243026, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨8433247762, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨187617115, 429981696⟩, true, 16, 16⟩,
     ⟨⟨10673329204, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r25765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60787945234 139314069504 :=
  path (face J) hinv route12r25765 (by decide +kernel)

/-- Row (2,12), `t = 25927 + 59049z`: buyer `61170151186 + 139314069504z`. -/
def route12r25927 : Chain :=
  ⟨⟨61170151186, 139314069504⟩, 18,
    [⟨⟨14320584091, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨16972544107, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r25927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61170151186 139314069504 :=
  path (face J) hinv route12r25927 (by decide +kernel)

/-- Row (2,12), `t = 25943 + 59049z`: buyer `61207899922 + 139314069504z`. -/
def route12r25943 : Chain :=
  ⟨⟨61207899922, 139314069504⟩, 18,
    [⟨⟨28658842930, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨28658842939, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8491509019, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r25943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61207899922 139314069504 :=
  path (face J) hinv route12r25943 (by decide +kernel)

/-- Row (2,12), `t = 26008 + 59049z`: buyer `61361254162 + 139314069504z`. -/
def route12r26008 : Chain :=
  ⟨⟨61361254162, 139314069504⟩, 18,
    [⟨⟨34051136779, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨189386587, 429981696⟩, true, 16, 16⟩,
     ⟨⟨34051136914, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6384588148, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r26008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61361254162 139314069504 :=
  path (face J) hinv route12r26008 (by decide +kernel)

/-- Row (2,12), `t = 26470 + 59049z`: buyer `62451248914 + 139314069504z`. -/
def route12r26470 : Chain :=
  ⟨⟨62451248914, 139314069504⟩, 18,
    [⟨⟨43861508155, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨14620502548, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨21930754123, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨17328003220, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r26470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62451248914 139314069504 :=
  path (face J) hinv route12r26470 (by decide +kernel)

/-- Row (2,12), `t = 26488 + 59049z`: buyer `62493716242 + 139314069504z`. -/
def route12r26488 : Chain :=
  ⟨⟨62493716242, 139314069504⟩, 18,
    [⟨⟨8669893195, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨34679572786, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨58521779083, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r26488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62493716242 139314069504 :=
  path (face J) hinv route12r26488 (by decide +kernel)

/-- Row (2,12), `t = 26510 + 59049z`: buyer `62545620754 + 139314069504z`. -/
def route12r26510 : Chain :=
  ⟨⟨62545620754, 139314069504⟩, 18,
    [⟨⟨1220216347, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨34708376107, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r26510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62545620754 139314069504 :=
  path (face J) hinv route12r26510 (by decide +kernel)

/-- Row (2,12), `t = 26575 + 59049z`: buyer `62698974994 + 139314069504z`. -/
def route12r26575 : Chain :=
  ⟨⟨62698974994, 139314069504⟩, 18,
    [⟨⟨11008873522, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨193515355, 429981696⟩, true, 16, 16⟩,
     ⟨⟨39142661554, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨8698369204, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r26575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62698974994 139314069504 :=
  path (face J) hinv route12r26575 (by decide +kernel)

/-- Row (2,12), `t = 26783 + 59049z`: buyer `63189708562 + 139314069504z`. -/
def route12r26783 : Chain :=
  ⟨⟨63189708562, 139314069504⟩, 18,
    [⟨⟨53316316594, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨44380151956, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨35065799218, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35065799083, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r26783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63189708562 139314069504 :=
  path (face J) hinv route12r26783 (by decide +kernel)

/-- Row (2,12), `t = 26834 + 59049z`: buyer `63310032658 + 139314069504z`. -/
def route12r26834 : Chain :=
  ⟨⟨63310032658, 139314069504⟩, 18,
    [⟨⟨1235129428, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨17566285204, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r26834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63310032658 139314069504 :=
  path (face J) hinv route12r26834 (by decide +kernel)

/-- Row (2,12), `t = 26965 + 59049z`: buyer `63619100434 + 139314069504z`. -/
def route12r26965 : Chain :=
  ⟨⟨63619100434, 139314069504⟩, 18,
    [⟨⟨16755647851, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨35304081067, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r26965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63619100434 139314069504 :=
  path (face J) hinv route12r26965 (by decide +kernel)

/-- Row (2,12), `t = 27034 + 59049z`: buyer `63781891858 + 139314069504z`. -/
def route12r27034 : Chain :=
  ⟨⟨63781891858, 139314069504⟩, 18,
    [⟨⟨35394418738, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨59728081627, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r27034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63781891858 139314069504 :=
  path (face J) hinv route12r27034 (by decide +kernel)

/-- Row (2,12), `t = 27107 + 59049z`: buyer `63954120466 + 139314069504z`. -/
def route12r27107 : Chain :=
  ⟨⟨63954120466, 139314069504⟩, 18,
    [⟨⟨53961289138, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨19963121275, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5483035, 11943936⟩, true, 14, 14⟩,
     ⟨⟨17744996692, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r27107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63954120466 139314069504 :=
  path (face J) hinv route12r27107 (by decide +kernel)

/-- Row (2,12), `t = 27276 + 59049z`: buyer `64352841490 + 139314069504z`. -/
def route12r27276 : Chain :=
  ⟨⟨64352841490, 139314069504⟩, 18,
    [⟨⟨1787578930, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨10725473611, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨35711255323, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4237224139, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨5649632155, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨14300631442, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r27276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64352841490 139314069504 :=
  path (face J) hinv route12r27276 (by decide +kernel)

/-- Row (2,12), `t = 27289 + 59049z`: buyer `64383512338 + 139314069504z`. -/
def route12r27289 : Chain :=
  ⟨⟨64383512338, 139314069504⟩, 18,
    [⟨⟨54323588530, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨20097154891, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨17864137675, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6358865428, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨17864137684, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r27289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64383512338 139314069504 :=
  path (face J) hinv route12r27289 (by decide +kernel)

/-- Row (2,12), `t = 27471 + 59049z`: buyer `64812904210 + 139314069504z`. -/
def route12r27471 : Chain :=
  ⟨⟨64812904210, 139314069504⟩, 18,
    [⟨⟨57611470411, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨17983278379, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17983278676, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r27471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64812904210 139314069504 :=
  path (face J) hinv route12r27471 (by decide +kernel)

/-- Row (2,12), `t = 27716 + 59049z`: buyer `65390931730 + 139314069504z`. -/
def route12r27716 : Chain :=
  ⟨⟨65390931730, 139314069504⟩, 18,
    [⟨⟨22963070674, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨36287321563, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨358797979, 764411904⟩, false, 20, 20⟩,
     ⟨⟨40823236756, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r27716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65390931730 139314069504 :=
  path (face J) hinv route12r27716 (by decide +kernel)

/-- Row (2,12), `t = 27805 + 59049z`: buyer `65600909074 + 139314069504z`. -/
def route12r27805 : Chain :=
  ⟨⟨65600909074, 139314069504⟩, 18,
    [⟨⟨36403844059, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6825720763, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨61431486868, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r27805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65600909074 139314069504 :=
  path (face J) hinv route12r27805 (by decide +kernel)

/-- Row (2,12), `t = 27808 + 59049z`: buyer `65607986962 + 139314069504z`. -/
def route12r27808 : Chain :=
  ⟨⟨65607986962, 139314069504⟩, 18,
    [⟨⟨12959602363, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20479371634, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨36407771794, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r27808_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65607986962 139314069504 :=
  path (face J) hinv route12r27808 (by decide +kernel)

/-- Row (2,12), `t = 27851 + 59049z`: buyer `65709436690 + 139314069504z`. -/
def route12r27851 : Chain :=
  ⟨⟨65709436690, 139314069504⟩, 18,
    [⟨⟨36464069179, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7691639572, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15383279188, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r27851_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65709436690 139314069504 :=
  path (face J) hinv route12r27851 (by decide +kernel)

/-- Row (2,12), `t = 27916 + 59049z`: buyer `65862790930 + 139314069504z`. -/
def route12r27916 : Chain :=
  ⟨⟨65862790930, 139314069504⟩, 18,
    [⟨⟨54823754836, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨142770196, 301989888⟩, false, 25, 25⟩,
     ⟨⟨23128771348, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨64319131, 136048896⟩, true, 8, 8⟩,
     ⟨⟨11564385787, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r27916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65862790930 139314069504 :=
  path (face J) hinv route12r27916 (by decide +kernel)

/-- Row (2,12), `t = 27925 + 59049z`: buyer `65884024594 + 139314069504z`. -/
def route12r27925 : Chain :=
  ⟨⟨65884024594, 139314069504⟩, 18,
    [⟨⟨55589645746, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨18280476532, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27420714802, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r27925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65884024594 139314069504 :=
  path (face J) hinv route12r27925 (by decide +kernel)

/-- Row (2,12), `t = 28109 + 59049z`: buyer `66318135058 + 139314069504z`. -/
def route12r28109 : Chain :=
  ⟨⟨66318135058, 139314069504⟩, 18,
    [⟨⟨18400926763, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨307028404, 644972544⟩, false, 15, 15⟩,
     ⟨⟨17466504724, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨31051563922, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r28109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66318135058 139314069504 :=
  path (face J) hinv route12r28109 (by decide +kernel)

/-- Row (2,12), `t = 28250 + 59049z`: buyer `66650795794 + 139314069504z`. -/
def route12r28250 : Chain :=
  ⟨⟨66650795794, 139314069504⟩, 18,
    [⟨⟨55479684907, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨13165589332, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨18493228306, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r28250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66650795794 139314069504 :=
  path (face J) hinv route12r28250 (by decide +kernel)

/-- Row (2,12), `t = 28354 + 59049z`: buyer `66896162578 + 139314069504z`. -/
def route12r28354 : Chain :=
  ⟨⟨66896162578, 139314069504⟩, 18,
    [⟨⟨35237484811, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6960490795, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨37122617746, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r28354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66896162578 139314069504 :=
  path (face J) hinv route12r28354 (by decide +kernel)

/-- Row (2,12), `t = 28432 + 59049z`: buyer `67080187666 + 139314069504z`. -/
def route12r28432 : Chain :=
  ⟨⟨67080187666, 139314069504⟩, 18,
    [⟨⟨5969416114, 12397455648⟩, false, 5, 5⟩,
     ⟨⟨55837107892, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨18612369298, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r28432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67080187666 139314069504 :=
  path (face J) hinv route12r28432 (by decide +kernel)

/-- Row (2,12), `t = 28445 + 59049z`: buyer `67110858514 + 139314069504z`. -/
def route12r28445 : Chain :=
  ⟨⟨67110858514, 139314069504⟩, 18,
    [⟨⟨23567050450, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨13256465842, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨7855683499, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨368235163, 764411904⟩, true, 20, 20⟩,
     ⟨⟨37241758738, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r28445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67110858514 139314069504 :=
  path (face J) hinv route12r28445 (by decide +kernel)

/-- Row (2,12), `t = 28484 + 59049z`: buyer `67202871058 + 139314069504z`. -/
def route12r28484 : Chain :=
  ⟨⟨67202871058, 139314069504⟩, 18,
    [⟨⟨41954421556, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9323204779, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨37292819131, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3986889076, 8264970432⟩, true, 6, 6⟩,
     ⟨⟨13984807186, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r28484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67202871058 139314069504 :=
  path (face J) hinv route12r28484 (by decide +kernel)

/-- Row (2,12), `t = 28614 + 59049z`: buyer `67509579538 + 139314069504z`. -/
def route12r28614 : Chain :=
  ⟨⟨67509579538, 139314069504⟩, 18,
    [⟨⟨56961207730, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨40005676756, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨5926766923, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨14240301940, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨26670451186, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨18731510290, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r28614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67509579538 139314069504 :=
  path (face J) hinv route12r28614 (by decide +kernel)

/-- Row (2,12), `t = 28624 + 59049z`: buyer `67533172498 + 139314069504z`. -/
def route12r28624 : Chain :=
  ⟨⟨67533172498, 139314069504⟩, 18,
    [⟨⟨37476112987, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨14053542418, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨23715352756, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r28624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67533172498 139314069504 :=
  path (face J) hinv route12r28624 (by decide +kernel)

/-- Row (2,12), `t = 28648 + 59049z`: buyer `67589795602 + 139314069504z`. -/
def route12r28648 : Chain :=
  ⟨⟨67589795602, 139314069504⟩, 18,
    [⟨⟨31646982484, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨37507534795, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r28648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67589795602 139314069504 :=
  path (face J) hinv route12r28648 (by decide +kernel)

/-- Row (2,12), `t = 29066 + 59049z`: buyer `68575981330 + 139314069504z`. -/
def route12r29066 : Chain :=
  ⟨⟨68575981330, 139314069504⟩, 18,
    [⟨⟨19027398898, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6020387947, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨28541098027, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨66968731, 136048896⟩, true, 8, 8⟩,
     ⟨⟨19027398907, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r29066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68575981330 139314069504 :=
  path (face J) hinv route12r29066 (by decide +kernel)

/-- Row (2,12), `t = 29194 + 59049z`: buyer `68877971218 + 139314069504z`. -/
def route12r29194 : Chain :=
  ⟨⟨68877971218, 139314069504⟩, 18,
    [⟨⟨24187600315, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨38222380747, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r29194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68877971218 139314069504 :=
  path (face J) hinv route12r29194 (by decide +kernel)

/-- Row (2,12), `t = 29252 + 59049z`: buyer `69014810386 + 139314069504z`. -/
def route12r29252 : Chain :=
  ⟨⟨69014810386, 139314069504⟩, 18,
    [⟨⟨4787289595, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨48471307156, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r29252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69014810386 139314069504 :=
  path (face J) hinv route12r29252 (by decide +kernel)

/-- Row (2,12), `t = 29264 + 59049z`: buyer `69043121938 + 139314069504z`. -/
def route12r29264 : Chain :=
  ⟨⟨69043121938, 139314069504⟩, 18,
    [⟨⟨58255134130, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨14367760372, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4789253458, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r29264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69043121938 139314069504 :=
  path (face J) hinv route12r29264 (by decide +kernel)

/-- Row (2,12), `t = 29353 + 59049z`: buyer `69253099282 + 139314069504z`. -/
def route12r29353 : Chain :=
  ⟨⟨69253099282, 139314069504⟩, 18,
    [⟨⟨38430550162, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨337768507, 679477248⟩, true, 23, 23⟩,
     ⟨⟨24319332532, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r29353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69253099282 139314069504 :=
  path (face J) hinv route12r29353 (by decide +kernel)

/-- Row (2,12), `t = 29374 + 59049z`: buyer `69302644498 + 139314069504z`. -/
def route12r29374 : Chain :=
  ⟨⟨69302644498, 139314069504⟩, 18,
    [⟨⟨43265299762, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨38458044235, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19229022100, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨20534116852, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨4056121819, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨12168365563, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r29374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69302644498 139314069504 :=
  path (face J) hinv route12r29374 (by decide +kernel)

/-- Row (2,12), `t = 29612 + 59049z`: buyer `69864156946 + 139314069504z`. -/
def route12r29612 : Chain :=
  ⟨⟨69864156946, 139314069504⟩, 18,
    [⟨⟨36800872795, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨21807924436, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨43615849330, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨19384821883, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r29612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69864156946 139314069504 :=
  path (face J) hinv route12r29612 (by decide +kernel)

/-- Row (2,12), `t = 29831 + 59049z`: buyer `70380842770 + 139314069504z`. -/
def route12r29831 : Chain :=
  ⟨⟨70380842770, 139314069504⟩, 18,
    [⟨⟨39056367700, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39056367691, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r29831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70380842770 139314069504 :=
  path (face J) hinv route12r29831 (by decide +kernel)

/-- Row (2,12), `t = 29921 + 59049z`: buyer `70593179410 + 139314069504z`. -/
def route12r29921 : Chain :=
  ⟨⟨70593179410, 139314069504⟩, 18,
    [⟨⟨39174199435, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨22035487186, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r29921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70593179410 139314069504 :=
  path (face J) hinv route12r29921 (by decide +kernel)

/-- Row (2,12), `t = 29926 + 59049z`: buyer `70604975890 + 139314069504z`. -/
def route12r29926 : Chain :=
  ⟨⟨70604975890, 139314069504⟩, 18,
    [⟨⟨19590372820, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5509792315, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨19857649492, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨58771118539, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨22039169428, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r29926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70604975890 139314069504 :=
  path (face J) hinv route12r29926 (by decide +kernel)

/-- Row (2,12), `t = 30220 + 59049z`: buyer `71298608914 + 139314069504z`. -/
def route12r30220 : Chain :=
  ⟨⟨71298608914, 139314069504⟩, 18,
    [⟨⟨12518822962, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨220057435, 429981696⟩, true, 16, 16⟩,
     ⟨⟨9891415675, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r30220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71298608914 139314069504 :=
  path (face J) hinv route12r30220 (by decide +kernel)

/-- Row (2,12), `t = 30263 + 59049z`: buyer `71400058642 + 139314069504z`. -/
def route12r30263 : Chain :=
  ⟨⟨71400058642, 139314069504⟩, 18,
    [⟨⟨7051857643, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨39621960091, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r30263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71400058642 139314069504 :=
  path (face J) hinv route12r30263 (by decide +kernel)

/-- Row (2,12), `t = 30343 + 59049z`: buyer `71588802322 + 139314069504z`. -/
def route12r30343 : Chain :=
  ⟨⟨71588802322, 139314069504⟩, 18,
    [⟨⟨18854663986, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨19863349723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨59590049140, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r30343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71588802322 139314069504 :=
  path (face J) hinv route12r30343 (by decide +kernel)

/-- Row (2,12), `t = 30363 + 59049z`: buyer `71635988242 + 139314069504z`. -/
def route12r30363 : Chain :=
  ⟨⟨71635988242, 139314069504⟩, 18,
    [⟨⟨28300637323, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨5969665684, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨4249888948, 8264970432⟩, false, 6, 6⟩,
     ⟨⟨21225477979, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3357936946, 6530347008⟩, true, 12, 12⟩,
     ⟨⟨19876442068, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15919108498, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r30363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71635988242 139314069504 :=
  path (face J) hinv route12r30363 (by decide +kernel)

/-- Row (2,12), `t = 30445 + 59049z`: buyer `71829450514 + 139314069504z`. -/
def route12r30445 : Chain :=
  ⟨⟨71829450514, 139314069504⟩, 18,
    [⟨⟨5605346539, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨39860242075, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r30445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71829450514 139314069504 :=
  path (face J) hinv route12r30445 (by decide +kernel)

/-- Row (2,12), `t = 30536 + 59049z`: buyer `72044146450 + 139314069504z`. -/
def route12r30536 : Chain :=
  ⟨⟨72044146450, 139314069504⟩, 18,
    [⟨⟨39979383067, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r30536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72044146450 139314069504 :=
  path (face J) hinv route12r30536 (by decide +kernel)

/-- Row (2,12), `t = 30579 + 59049z`: buyer `72145596178 + 139314069504z`. -/
def route12r30579 : Chain :=
  ⟨⟨72145596178, 139314069504⟩, 18,
    [⟨⟨2004044338, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨12024266059, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨20017840276, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22520070388, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨16032354706, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r30579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72145596178 139314069504 :=
  path (face J) hinv route12r30579 (by decide +kernel)

/-- Row (2,12), `t = 30785 + 59049z`: buyer `72631611154 + 139314069504z`. -/
def route12r30785 : Chain :=
  ⟨⟨72631611154, 139314069504⟩, 18,
    [⟨⟨25505750962, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1195582123, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨20152692658, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨40305384244, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r30785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72631611154 139314069504 :=
  path (face J) hinv route12r30785 (by decide +kernel)

/-- Row (2,12), `t = 30900 + 59049z`: buyer `72902930194 + 139314069504z`. -/
def route12r30900 : Chain :=
  ⟨⟨72902930194, 139314069504⟩, 18,
    [⟨⟨64802604619, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨40455947035, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r30900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72902930194 139314069504 :=
  path (face J) hinv route12r30900 (by decide +kernel)

/-- Row (2,12), `t = 30967 + 59049z`: buyer `73061003026 + 139314069504z`. -/
def route12r30967 : Chain :=
  ⟨⟨73061003026, 139314069504⟩, 18,
    [⟨⟨14431803067, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2405300491, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨676490770, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨40543666228, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r30967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73061003026 139314069504 :=
  path (face J) hinv route12r30967 (by decide +kernel)

/-- Row (2,12), `t = 31058 + 59049z`: buyer `73275698962 + 139314069504z`. -/
def route12r31058 : Chain :=
  ⟨⟨73275698962, 139314069504⟩, 18,
    [⟨⟨40662807211, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨40662807220, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r31058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73275698962 139314069504 :=
  path (face J) hinv route12r31058 (by decide +kernel)

/-- Row (2,12), `t = 31111 + 59049z`: buyer `73400741650 + 139314069504z`. -/
def route12r31111 : Chain :=
  ⟨⟨73400741650, 139314069504⟩, 18,
    [⟨⟨21748367890, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨20366098507, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15274573588, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨22911860827, 43486543872⟩, true, 29, 29⟩], 18⟩

theorem row12r31111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73400741650 139314069504 :=
  path (face J) hinv route12r31111 (by decide +kernel)

/-- Row (2,12), `t = 31264 + 59049z`: buyer `73761713938 + 139314069504z`. -/
def route12r31264 : Chain :=
  ⟨⟨73761713938, 139314069504⟩, 18,
    [⟨⟨40932511003, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r31264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73761713938 139314069504 :=
  path (face J) hinv route12r31264 (by decide +kernel)

/-- Row (2,12), `t = 31355 + 59049z`: buyer `73976409874 + 139314069504z`. -/
def route12r31355 : Chain :=
  ⟨⟨73976409874, 139314069504⟩, 18,
    [⟨⟨5131456498, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11545777099, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨41051651995, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r31355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73976409874 139314069504 :=
  path (face J) hinv route12r31355 (by decide +kernel)

/-- Row (2,12), `t = 31537 + 59049z`: buyer `74405801746 + 139314069504z`. -/
def route12r31537 : Chain :=
  ⟨⟨74405801746, 139314069504⟩, 18,
    [⟨⟨41289933979, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r31537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74405801746 139314069504 :=
  path (face J) hinv route12r31537 (by decide +kernel)

/-- Row (2,12), `t = 31648 + 59049z`: buyer `74667683602 + 139314069504z`. -/
def route12r31648 : Chain :=
  ⟨⟨74667683602, 139314069504⟩, 18,
    [⟨⟨41435259796, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10358814898, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨62152889707, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r31648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74667683602 139314069504 :=
  path (face J) hinv route12r31648 (by decide +kernel)

/-- Row (2,12), `t = 31675 + 59049z`: buyer `74731384594 + 139314069504z`. -/
def route12r31675 : Chain :=
  ⟨⟨74731384594, 139314069504⟩, 18,
    [⟨⟨10367652331, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨41470609330, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23327217748, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r31675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74731384594 139314069504 :=
  path (face J) hinv route12r31675 (by decide +kernel)

/-- Row (2,12), `t = 31719 + 59049z`: buyer `74835193618 + 139314069504z`. -/
def route12r31719 : Chain :=
  ⟨⟨74835193618, 139314069504⟩, 18,
    [⟨⟨41528215963, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r31719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74835193618 139314069504 :=
  path (face J) hinv route12r31719 (by decide +kernel)

/-- Row (2,12), `t = 31786 + 59049z`: buyer `74993266450 + 139314069504z`. -/
def route12r31786 : Chain :=
  ⟨⟨74993266450, 139314069504⟩, 18,
    [⟨⟨19751312971, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5852240884, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7802987851, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨41615935156, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r31786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74993266450 139314069504 :=
  path (face J) hinv route12r31786 (by decide +kernel)

/-- Row (2,12), `t = 31810 + 59049z`: buyer `75049889554 + 139314069504z`. -/
def route12r31810 : Chain :=
  ⟨⟨75049889554, 139314069504⟩, 18,
    [⟨⟨41647356955, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r31810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75049889554 139314069504 :=
  path (face J) hinv route12r31810 (by decide +kernel)

/-- Row (2,12), `t = 31969 + 59049z`: buyer `75425017618 + 139314069504z`. -/
def route12r31969 : Chain :=
  ⟨⟨75425017618, 139314069504⟩, 18,
    [⟨⟨41855526379, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r31969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75425017618 139314069504 :=
  path (face J) hinv route12r31969 (by decide +kernel)

/-- Row (2,12), `t = 32164 + 59049z`: buyer `75885080338 + 139314069504z`. -/
def route12r32164 : Chain :=
  ⟨⟨75885080338, 139314069504⟩, 18,
    [⟨⟨47374682059, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨21055414258, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5263853563, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r32164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75885080338 139314069504 :=
  path (face J) hinv route12r32164 (by decide +kernel)

/-- Row (2,12), `t = 32515 + 59049z`: buyer `76713193234 + 139314069504z`. -/
def route12r32515 : Chain :=
  ⟨⟨76713193234, 139314069504⟩, 18,
    [⟨⟨42570372331, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r32515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76713193234 139314069504 :=
  path (face J) hinv route12r32515 (by decide +kernel)

/-- Row (2,12), `t = 32590 + 59049z`: buyer `76890140434 + 139314069504z`. -/
def route12r32590 : Chain :=
  ⟨⟨76890140434, 139314069504⟩, 18,
    [⟨⟨10667141362, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5062725298, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨15188175892, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨24001068052, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨48002136139, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r32590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76890140434 139314069504 :=
  path (face J) hinv route12r32590 (by decide +kernel)

/-- Row (2,12), `t = 32614 + 59049z`: buyer `76946763538 + 139314069504z`. -/
def route12r32614 : Chain :=
  ⟨⟨76946763538, 139314069504⟩, 18,
    [⟨⟨40531628530, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨21349993627, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r32614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76946763538 139314069504 :=
  path (face J) hinv route12r32614 (by decide +kernel)

/-- Row (2,12), `t = 32833 + 59049z`: buyer `77463449362 + 139314069504z`. -/
def route12r32833 : Chain :=
  ⟨⟨77463449362, 139314069504⟩, 18,
    [⟨⟨27202528171, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨68856399883, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨5738033323, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨42986711179, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r32833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77463449362 139314069504 :=
  path (face J) hinv route12r32833 (by decide +kernel)

/-- Row (2,12), `t = 32839 + 59049z`: buyer `77477605138 + 139314069504z`. -/
def route12r32839 : Chain :=
  ⟨⟨77477605138, 139314069504⟩, 18,
    [⟨⟨27207499195, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨10202812210, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨21497283316, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r32839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77477605138 139314069504 :=
  path (face J) hinv route12r32839 (by decide +kernel)

/-- Row (2,12), `t = 32887 + 59049z`: buyer `77590851346 + 139314069504z`. -/
def route12r32887 : Chain :=
  ⟨⟨77590851346, 139314069504⟩, 18,
    [⟨⟨54494534827, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨21528705115, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r32887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77590851346 139314069504 :=
  path (face J) hinv route12r32887 (by decide +kernel)

/-- Row (2,12), `t = 32923 + 59049z`: buyer `77675786002 + 139314069504z`. -/
def route12r32923 : Chain :=
  ⟨⟨77675786002, 139314069504⟩, 18,
    [⟨⟨20457820180, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨21552271282, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨43104542932, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r32923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77675786002 139314069504 :=
  path (face J) hinv route12r32923 (by decide +kernel)

/-- Row (2,12), `t = 32981 + 59049z`: buyer `77812625170 + 139314069504z`. -/
def route12r32981 : Chain :=
  ⟨⟨77812625170, 139314069504⟩, 18,
    [⟨⟨5397559867, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨72867058228, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r32981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77812625170 139314069504 :=
  path (face J) hinv route12r32981 (by decide +kernel)

/-- Row (2,12), `t = 33061 + 59049z`: buyer `78001368850 + 139314069504z`. -/
def route12r33061 : Chain :=
  ⟨⟨78001368850, 139314069504⟩, 18,
    [⟨⟨41087140786, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨30815355691, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨9130475764, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨43285217851, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨76173211, 136048896⟩, true, 8, 8⟩,
     ⟨⟨43285218283, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r33061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78001368850 139314069504 :=
  path (face J) hinv route12r33061 (by decide +kernel)

/-- Row (2,12), `t = 33160 + 59049z`: buyer `78234939154 + 139314069504z`. -/
def route12r33160 : Chain :=
  ⟨⟨78234939154, 139314069504⟩, 18,
    [⟨⟨73262531035, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨21707416603, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r33160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78234939154 139314069504 :=
  path (face J) hinv route12r33160 (by decide +kernel)

/-- Row (2,12), `t = 33287 + 59049z`: buyer `78534569746 + 139314069504z`. -/
def route12r33287 : Chain :=
  ⟨⟨78534569746, 139314069504⟩, 18,
    [⟨⟨49028745259, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨363585970, 644972544⟩, true, 15, 15⟩,
     ⟨⟨43581106900, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r33287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78534569746 139314069504 :=
  path (face J) hinv route12r33287 (by decide +kernel)

/-- Row (2,12), `t = 33295 + 59049z`: buyer `78553444114 + 139314069504z`. -/
def route12r33295 : Chain :=
  ⟨⟨78553444114, 139314069504⟩, 18,
    [⟨⟨21795790411, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1532516491, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨76712347, 136048896⟩, true, 8, 8⟩,
     ⟨⟨24520264219, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r33295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78553444114 139314069504 :=
  path (face J) hinv route12r33295 (by decide +kernel)

/-- Row (2,12), `t = 33379 + 59049z`: buyer `78751624978 + 139314069504z`. -/
def route12r33379 : Chain :=
  ⟨⟨78751624978, 139314069504⟩, 18,
    [⟨⟨18436594411, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨43701557131, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r33379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78751624978 139314069504 :=
  path (face J) hinv route12r33379 (by decide +kernel)

/-- Row (2,12), `t = 33385 + 59049z`: buyer `78765780754 + 139314069504z`. -/
def route12r33385 : Chain :=
  ⟨⟨78765780754, 139314069504⟩, 18,
    [⟨⟨73759633714, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨18439908427, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨21854706292, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r33385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78765780754 139314069504 :=
  path (face J) hinv route12r33385 (by decide +kernel)

/-- Row (2,12), `t = 33436 + 59049z`: buyer `78886104850 + 139314069504z`. -/
def route12r33436 : Chain :=
  ⟨⟨78886104850, 139314069504⟩, 18,
    [⟨⟨65664275860, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨21888091954, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r33436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78886104850 139314069504 :=
  path (face J) hinv route12r33436 (by decide +kernel)

/-- Row (2,12), `t = 33469 + 59049z`: buyer `78963961618 + 139314069504z`. -/
def route12r33469 : Chain :=
  ⟨⟨78963961618, 139314069504⟩, 18,
    [⟨⟨46793458738, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10954847179, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨43819388884, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r33469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78963961618 139314069504 :=
  path (face J) hinv route12r33469 (by decide +kernel)

/-- Row (2,12), `t = 33476 + 59049z`: buyer `78980476690 + 139314069504z`. -/
def route12r33476 : Chain :=
  ⟨⟨78980476690, 139314069504⟩, 18,
    [⟨⟨21914276779, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17551217035, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨2739284596, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨21914276788, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r33476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78980476690 139314069504 :=
  path (face J) hinv route12r33476 (by decide +kernel)

/-- Row (2,12), `t = 33658 + 59049z`: buyer `79409868562 + 139314069504z`. -/
def route12r33658 : Chain :=
  ⟨⟨79409868562, 139314069504⟩, 18,
    [⟨⟨47057699890, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨30636523, 53747712⟩, true, 13, 13⟩,
     ⟨⟨22033417780, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r33658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79409868562 139314069504 :=
  path (face J) hinv route12r33658 (by decide +kernel)

/-- Row (2,12), `t = 33742 + 59049z`: buyer `79608049426 + 139314069504z`. -/
def route12r33742 : Chain :=
  ⟨⟨79608049426, 139314069504⟩, 18,
    [⟨⟨44176811851, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨44176811860, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r33742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79608049426 139314069504 :=
  path (face J) hinv route12r33742 (by decide +kernel)

/-- Row (2,12), `t = 33748 + 59049z`: buyer `79622205202 + 139314069504z`. -/
def route12r33748 : Chain :=
  ⟨⟨79622205202, 139314069504⟩, 18,
    [⟨⟨67181235634, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨22092333652, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22092333490, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13980304891, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r33748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79622205202 139314069504 :=
  path (face J) hinv route12r33748 (by decide +kernel)

/-- Row (2,12), `t = 33751 + 59049z`: buyer `79629283090 + 139314069504z`. -/
def route12r33751 : Chain :=
  ⟨⟨79629283090, 139314069504⟩, 18,
    [⟨⟨22094297515, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r33751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79629283090 139314069504 :=
  path (face J) hinv route12r33751 (by decide +kernel)

/-- Row (2,12), `t = 33800 + 59049z`: buyer `79744888594 + 139314069504z`. -/
def route12r33800 : Chain :=
  ⟨⟨79744888594, 139314069504⟩, 18,
    [⟨⟨67284749746, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨4667282002, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨22126373938, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r33800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79744888594 139314069504 :=
  path (face J) hinv route12r33800 (by decide +kernel)

/-- Row (2,12), `t = 33924 + 59049z`: buyer `80037441298 + 139314069504z`. -/
def route12r33924 : Chain :=
  ⟨⟨80037441298, 139314069504⟩, 18,
    [⟨⟨71144392267, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨44415093682, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨44415093844, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r33924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80037441298 139314069504 :=
  path (face J) hinv route12r33924 (by decide +kernel)

/-- Row (2,12), `t = 34073 + 59049z`: buyer `80388976402 + 139314069504z`. -/
def route12r34073 : Chain :=
  ⟨⟨80388976402, 139314069504⟩, 18,
    [⟨⟨66915256276, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨33457628116, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨22305085426, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r34073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80388976402 139314069504 :=
  path (face J) hinv route12r34073 (by decide +kernel)

/-- Row (2,12), `t = 34255 + 59049z`: buyer `80818368274 + 139314069504z`. -/
def route12r34255 : Chain :=
  ⟨⟨80818368274, 139314069504⟩, 18,
    [⟨⟨68190498226, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨67272679243, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨22424226427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨22424226418, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r34255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80818368274 139314069504 :=
  path (face J) hinv route12r34255 (by decide +kernel)

/-- Row (2,12), `t = 34403 + 59049z`: buyer `81167544082 + 139314069504z`. -/
def route12r34403 : Chain :=
  ⟨⟨81167544082, 139314069504⟩, 18,
    [⟨⟨45042220594, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4008273778, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨45042220603, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r34403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81167544082 139314069504 :=
  path (face J) hinv route12r34403 (by decide +kernel)

/-- Row (2,12), `t = 34459 + 59049z`: buyer `81299664658 + 139314069504z`. -/
def route12r34459 : Chain :=
  ⟨⟨81299664658, 139314069504⟩, 18,
    [⟨⟨21412257355, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7137419131, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨352465138, 603979776⟩, true, 26, 26⟩,
     ⟨⟨50754980404, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r34459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81299664658 139314069504 :=
  path (face J) hinv route12r34459 (by decide +kernel)

/-- Row (2,12), `t = 34477 + 59049z`: buyer `81342131986 + 139314069504z`. -/
def route12r34477 : Chain :=
  ⟨⟨81342131986, 139314069504⟩, 18,
    [⟨⟨22569552244, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2115895636, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨11284776082, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14282294779, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r34477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81342131986 139314069504 :=
  path (face J) hinv route12r34477 (by decide +kernel)

/-- Row (2,12), `t = 34516 + 59049z`: buyer `81434144530 + 139314069504z`. -/
def route12r34516 : Chain :=
  ⟨⟨81434144530, 139314069504⟩, 18,
    [⟨⟨45190164907, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9532300411, 16307453952⟩, false, 26, 26⟩], 18⟩

theorem row12r34516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81434144530 139314069504 :=
  path (face J) hinv route12r34516 (by decide +kernel)

/-- Row (2,12), `t = 34585 + 59049z`: buyer `81596935954 + 139314069504z`. -/
def route12r34585 : Chain :=
  ⟨⟨81596935954, 139314069504⟩, 18,
    [⟨⟨11320125643, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨76410848116, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r34585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81596935954 139314069504 :=
  path (face J) hinv route12r34585 (by decide +kernel)

/-- Row (2,12), `t = 34652 + 59049z`: buyer `81755008786 + 139314069504z`. -/
def route12r34652 : Chain :=
  ⟨⟨81755008786, 139314069504⟩, 18,
    [⟨⟨68980788658, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨45368221771, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45368221780, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r34652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81755008786 139314069504 :=
  path (face J) hinv route12r34652 (by decide +kernel)

/-- Row (2,12), `t = 34670 + 59049z`: buyer `81797476114 + 139314069504z`. -/
def route12r34670 : Chain :=
  ⟨⟨81797476114, 139314069504⟩, 18,
    [⟨⟨11347947028, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨378692020, 644972544⟩, false, 15, 15⟩,
     ⟨⟨21543368212, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨38299321234, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r34670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81797476114 139314069504 :=
  path (face J) hinv route12r34670 (by decide +kernel)

/-- Row (2,12), `t = 34767 + 59049z`: buyer `82026327826 + 139314069504z`. -/
def route12r34767 : Chain :=
  ⟨⟨82026327826, 139314069504⟩, 18,
    [⟨⟨14402427931, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨45518784571, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r34767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82026327826 139314069504 :=
  path (face J) hinv route12r34767 (by decide +kernel)

/-- Row (2,12), `t = 34934 + 59049z`: buyer `82420330258 + 139314069504z`. -/
def route12r34934 : Chain :=
  ⟨⟨82420330258, 139314069504⟩, 18,
    [⟨⟨22868713963, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r34934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82420330258 139314069504 :=
  path (face J) hinv route12r34934 (by decide +kernel)

/-- Row (2,12), `t = 34949 + 59049z`: buyer `82455719698 + 139314069504z`. -/
def route12r34949 : Chain :=
  ⟨⟨82455719698, 139314069504⟩, 18,
    [⟨⟨11439266635, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨77215049812, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r34949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82455719698 139314069504 :=
  path (face J) hinv route12r34949 (by decide +kernel)

/-- Row (2,12), `t = 35253 + 59049z`: buyer `83172945682 + 139314069504z`. -/
def route12r35253 : Chain :=
  ⟨⟨83172945682, 139314069504⟩, 18,
    [⟨⟨9735836347, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨65716895755, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨23077538011, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨38943345394, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r35253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83172945682 139314069504 :=
  path (face J) hinv route12r35253 (by decide +kernel)

/-- Row (2,12), `t = 35586 + 59049z`: buyer `83958591250 + 139314069504z`. -/
def route12r35586 : Chain :=
  ⟨⟨83958591250, 139314069504⟩, 18,
    [⟨⟨46591053499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29483401042, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r35586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83958591250 139314069504 :=
  path (face J) hinv route12r35586 (by decide +kernel)

/-- Row (2,12), `t = 36152 + 59049z`: buyer `85293952786 + 139314069504z`. -/
def route12r36152 : Chain :=
  ⟨⟨85293952786, 139314069504⟩, 18,
    [⟨⟨71966772658, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨17991693163, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨47332084276, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24679963, 40310784⟩, false, 11, 11⟩,
     ⟨⟨22464250939, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r36152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85293952786 139314069504 :=
  path (face J) hinv route12r36152 (by decide +kernel)

/-- Row (2,12), `t = 36154 + 59049z`: buyer `85298671378 + 139314069504z`. -/
def route12r36154 : Chain :=
  ⟨⟨85298671378, 139314069504⟩, 18,
    [⟨⟨47334702763, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r36154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85298671378 139314069504 :=
  path (face J) hinv route12r36154 (by decide +kernel)

/-- Row (2,12), `t = 36244 + 59049z`: buyer `85511008018 + 139314069504z`. -/
def route12r36244 : Chain :=
  ⟨⟨85511008018, 139314069504⟩, 18,
    [⟨⟨47452534507, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22521417787, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨33782126356, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨47452534516, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r36244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85511008018 139314069504 :=
  path (face J) hinv route12r36244 (by decide +kernel)

/-- Row (2,12), `t = 36517 + 59049z`: buyer `86155095826 + 139314069504z`. -/
def route12r36517 : Chain :=
  ⟨⟨86155095826, 139314069504⟩, 18,
    [⟨⟨40339651627, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨17928734059, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨30254738644, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨47809957492, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r36517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86155095826 139314069504 :=
  path (face J) hinv route12r36517 (by decide +kernel)

/-- Row (2,12), `t = 36541 + 59049z`: buyer `86211718930 + 139314069504z`. -/
def route12r36541 : Chain :=
  ⟨⟨86211718930, 139314069504⟩, 18,
    [⟨⟨40916890036, 66119763456⟩, false, 9, 9⟩,
     ⟨⟨53821551700, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨47841379291, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r36541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86211718930 139314069504 :=
  path (face J) hinv route12r36541 (by decide +kernel)

/-- Row (2,12), `t = 36770 + 59049z`: buyer `86751997714 + 139314069504z`. -/
def route12r36770 : Chain :=
  ⟨⟨86751997714, 139314069504⟩, 18,
    [⟨⟨30464350354, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨3808043794, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨48141195634, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r36770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86751997714 139314069504 :=
  path (face J) hinv route12r36770 (by decide +kernel)

/-- Row (2,12), `t = 36881 + 59049z`: buyer `87013879570 + 139314069504z`. -/
def route12r36881 : Chain :=
  ⟨⟨87013879570, 139314069504⟩, 18,
    [⟨⟨73417960882, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨48286521451, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5729308939, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨19336417714, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨1074245419, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨22917235771, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r36881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87013879570 139314069504 :=
  path (face J) hinv route12r36881 (by decide +kernel)

/-- Row (2,12), `t = 36952 + 59049z`: buyer `87181389586 + 139314069504z`. -/
def route12r36952 : Chain :=
  ⟨⟨87181389586, 139314069504⟩, 18,
    [⟨⟨51663045682, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4535576011, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨12915761428, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨48379477618, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r36952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87181389586 139314069504 :=
  path (face J) hinv route12r36952 (by decide +kernel)

/-- Row (2,12), `t = 37063 + 59049z`: buyer `87443271442 + 139314069504z`. -/
def route12r37063 : Chain :=
  ⟨⟨87443271442, 139314069504⟩, 18,
    [⟨⟨15353551090, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨18196801291, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨10235700658, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨27295201963, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨48524803444, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r37063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87443271442 139314069504 :=
  path (face J) hinv route12r37063 (by decide +kernel)

/-- Row (2,12), `t = 37072 + 59049z`: buyer `87464505106 + 139314069504z`. -/
def route12r37072 : Chain :=
  ⟨⟨87464505106, 139314069504⟩, 18,
    [⟨⟨24268293307, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r37072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87464505106 139314069504 :=
  path (face J) hinv route12r37072 (by decide +kernel)

/-- Row (2,12), `t = 37178 + 59049z`: buyer `87714590482 + 139314069504z`. -/
def route12r37178 : Chain :=
  ⟨⟨87714590482, 139314069504⟩, 18,
    [⟨⟨17326338859, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨48675366235, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r37178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87714590482 139314069504 :=
  path (face J) hinv route12r37178 (by decide +kernel)

/-- Row (2,12), `t = 37239 + 59049z`: buyer `87858507538 + 139314069504z`. -/
def route12r37239 : Chain :=
  ⟨⟨87858507538, 139314069504⟩, 18,
    [⟨⟨2440514098, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨48755230066, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨73132845076, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨13712408308, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨19524112786, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r37239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87858507538 139314069504 :=
  path (face J) hinv route12r37239 (by decide +kernel)

/-- Row (2,12), `t = 37315 + 59049z`: buyer `88037814034 + 139314069504z`. -/
def route12r37315 : Chain :=
  ⟨⟨88037814034, 139314069504⟩, 18,
    [⟨⟨74281905586, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨48854732338, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r37315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88037814034 139314069504 :=
  path (face J) hinv route12r37315 (by decide +kernel)

/-- Row (2,12), `t = 37360 + 59049z`: buyer `88143982354 + 139314069504z`. -/
def route12r37360 : Chain :=
  ⟨⟨88143982354, 139314069504⟩, 18,
    [⟨⟨48913648219, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r37360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88143982354 139314069504 :=
  path (face J) hinv route12r37360 (by decide +kernel)

/-- Row (2,12), `t = 37440 + 59049z`: buyer `88332726034 + 139314069504z`. -/
def route12r37440 : Chain :=
  ⟨⟨88332726034, 139314069504⟩, 18,
    [⟨⟨10339816123, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨73527581332, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24509193778, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨41359264498, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r37440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88332726034 139314069504 :=
  path (face J) hinv route12r37440 (by decide +kernel)

/-- Row (2,12), `t = 37542 + 59049z`: buyer `88573374226 + 139314069504z`. -/
def route12r37542 : Chain :=
  ⟨⟨88573374226, 139314069504⟩, 18,
    [⟨⟨49151930203, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r37542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88573374226 139314069504 :=
  path (face J) hinv route12r37542 (by decide +kernel)

/-- Row (2,12), `t = 37610 + 59049z`: buyer `88733806354 + 139314069504z`. -/
def route12r37610 : Chain :=
  ⟨⟨88733806354, 139314069504⟩, 18,
    [⟨⟨49240958635, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23370220603, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r37610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88733806354 139314069504 :=
  path (face J) hinv route12r37610 (by decide +kernel)

/-- Row (2,12), `t = 37664 + 59049z`: buyer `88861208338 + 139314069504z`. -/
def route12r37664 : Chain :=
  ⟨⟨88861208338, 139314069504⟩, 18,
    [⟨⟨74976644530, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨55475614891, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6934451860, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨24655828843, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r37664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88861208338 139314069504 :=
  path (face J) hinv route12r37664 (by decide +kernel)

/-- Row (2,12), `t = 37675 + 59049z`: buyer `88887160594 + 139314069504z`. -/
def route12r37675 : Chain :=
  ⟨⟨88887160594, 139314069504⟩, 18,
    [⟨⟨55491816754, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨18497272114, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨12331514836, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r37675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88887160594 139314069504 :=
  path (face J) hinv route12r37675 (by decide +kernel)

/-- Row (2,12), `t = 38028 + 59049z`: buyer `89719992082 + 139314069504z`. -/
def route12r38028 : Chain :=
  ⟨⟨89719992082, 139314069504⟩, 18,
    [⟨⟨21004406011, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨24894110827, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r38028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89719992082 139314069504 :=
  path (face J) hinv route12r38028 (by decide +kernel)

/-- Row (2,12), `t = 38039 + 59049z`: buyer `89745944338 + 139314069504z`. -/
def route12r38039 : Chain :=
  ⟨⟨89745944338, 139314069504⟩, 18,
    [⟨⟨56027951218, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨194541499, 301989888⟩, true, 25, 25⟩,
     ⟨⟨12450655828, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r38039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89745944338 139314069504 :=
  path (face J) hinv route12r38039 (by decide +kernel)

/-- Row (2,12), `t = 38044 + 59049z`: buyer `89757740818 + 139314069504z`. -/
def route12r38044 : Chain :=
  ⟨⟨89757740818, 139314069504⟩, 18,
    [⟨⟨12452292379, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r38044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89757740818 139314069504 :=
  path (face J) hinv route12r38044 (by decide +kernel)

/-- Row (2,12), `t = 38255 + 59049z`: buyer `90255552274 + 139314069504z`. -/
def route12r38255 : Chain :=
  ⟨⟨90255552274, 139314069504⟩, 18,
    [⟨⟨25042709755, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r38255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90255552274 139314069504 :=
  path (face J) hinv route12r38255 (by decide +kernel)

/-- Row (2,12), `t = 38312 + 59049z`: buyer `90390032146 + 139314069504z`. -/
def route12r38312 : Chain :=
  ⟨⟨90390032146, 139314069504⟩, 18,
    [⟨⟨17854821163, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4702504267, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨9405009172, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨31741906708, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨12540011572, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r38312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90390032146 139314069504 :=
  path (face J) hinv route12r38312 (by decide +kernel)

/-- Row (2,12), `t = 38338 + 59049z`: buyer `90451373842 + 139314069504z`. -/
def route12r38338 : Chain :=
  ⟨⟨90451373842, 139314069504⟩, 18,
    [⟨⟨17866938043, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨50194086571, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r38338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90451373842 139314069504 :=
  path (face J) hinv route12r38338 (by decide +kernel)

/-- Row (2,12), `t = 38494 + 59049z`: buyer `90819424018 + 139314069504z`. -/
def route12r38494 : Chain :=
  ⟨⟨90819424018, 139314069504⟩, 18,
    [⟨⟨76628889010, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨11959759540, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨12599582068, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r38494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90819424018 139314069504 :=
  path (face J) hinv route12r38494 (by decide +kernel)

/-- Row (2,12), `t = 38662 + 59049z`: buyer `91215785746 + 139314069504z`. -/
def route12r38662 : Chain :=
  ⟨⟨91215785746, 139314069504⟩, 18,
    [⟨⟨18017932987, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨18981855163, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨25309140436, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r38662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91215785746 139314069504 :=
  path (face J) hinv route12r38662 (by decide +kernel)

/-- Row (2,12), `t = 38676 + 59049z`: buyer `91248815890 + 139314069504z`. -/
def route12r38676 : Chain :=
  ⟨⟨91248815890, 139314069504⟩, 18,
    [⟨⟨81110058571, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨21362320018, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨12659152564, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r38676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91248815890 139314069504 :=
  path (face J) hinv route12r38676 (by decide +kernel)

/-- Row (2,12), `t = 38746 + 59049z`: buyer `91413966610 + 139314069504z`. -/
def route12r38746 : Chain :=
  ⟨⟨91413966610, 139314069504⟩, 18,
    [⟨⟨16050737620, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨25364128690, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨50728257172, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r38746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91413966610 139314069504 :=
  path (face J) hinv route12r38746 (by decide +kernel)

/-- Row (2,12), `t = 38884 + 59049z`: buyer `91739549458 + 139314069504z`. -/
def route12r38884 : Chain :=
  ⟨⟨91739549458, 139314069504⟩, 18,
    [⟨⟨6363616564, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7159068658, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨50908932523, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r38884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91739549458 139314069504 :=
  path (face J) hinv route12r38884 (by decide +kernel)

/-- Row (2,12), `t = 39110 + 59049z`: buyer `92272750354 + 139314069504z`. -/
def route12r39110 : Chain :=
  ⟨⟨92272750354, 139314069504⟩, 18,
    [⟨⟨28802711890, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨57605423410, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨18226716148, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨51204821140, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r39110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92272750354 139314069504 :=
  path (face J) hinv route12r39110 (by decide +kernel)

/-- Row (2,12), `t = 39542 + 59049z`: buyer `93291966226 + 139314069504z`. -/
def route12r39542 : Chain :=
  ⟨⟨93291966226, 139314069504⟩, 18,
    [⟨⟨51770413531, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8190241300, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨910026802, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨87362572852, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r39542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93291966226 139314069504 :=
  path (face J) hinv route12r39542 (by decide +kernel)

/-- Row (2,12), `t = 39727 + 59049z`: buyer `93728435986 + 139314069504z`. -/
def route12r39727 : Chain :=
  ⟨⟨93728435986, 139314069504⟩, 18,
    [⟨⟨24685678612, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨52012623250, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r39727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93728435986 139314069504 :=
  path (face J) hinv route12r39727 (by decide +kernel)

/-- Row (2,12), `t = 39805 + 59049z`: buyer `93912461074 + 139314069504z`. -/
def route12r39805 : Chain :=
  ⟨⟨93912461074, 139314069504⟩, 18,
    [⟨⟨24734146123, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨58629087154, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨26057372050, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r39805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93912461074 139314069504 :=
  path (face J) hinv route12r39805 (by decide +kernel)

/-- Row (2,12), `t = 39961 + 59049z`: buyer `94280511250 + 139314069504z`. -/
def route12r39961 : Chain :=
  ⟨⟨94280511250, 139314069504⟩, 18,
    [⟨⟨39239239348, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13079746450, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r39961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94280511250 139314069504 :=
  path (face J) hinv route12r39961 (by decide +kernel)

/-- Row (2,12), `t = 40000 + 59049z`: buyer `94372523794 + 139314069504z`. -/
def route12r40000 : Chain :=
  ⟨⟨94372523794, 139314069504⟩, 18,
    [⟨⟨74565944722, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨52370046226, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r40000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94372523794 139314069504 :=
  path (face J) hinv route12r40000 (by decide +kernel)

/-- Row (2,12), `t = 40048 + 59049z`: buyer `94485770002 + 139314069504z`. -/
def route12r40048 : Chain :=
  ⟨⟨94485770002, 139314069504⟩, 18,
    [⟨⟨24885141067, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨26216444980, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26216445259, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨78649334740, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r40048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94485770002 139314069504 :=
  path (face J) hinv route12r40048 (by decide +kernel)

/-- Row (2,12), `t = 40091 + 59049z`: buyer `94587219730 + 139314069504z`. -/
def route12r40091 : Chain :=
  ⟨⟨94587219730, 139314069504⟩, 18,
    [⟨⟨22143875851, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨52489187218, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r40091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94587219730 139314069504 :=
  path (face J) hinv route12r40091 (by decide +kernel)

/-- Row (2,12), `t = 40117 + 59049z`: buyer `94648561426 + 139314069504z`. -/
def route12r40117 : Chain :=
  ⟨⟨94648561426, 139314069504⟩, 18,
    [⟨⟨79859723698, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨26261613748, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4924052587, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨44316473275, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨39392420626, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r40117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94648561426 139314069504 :=
  path (face J) hinv route12r40117 (by decide +kernel)

/-- Row (2,12), `t = 40156 + 59049z`: buyer `94740573970 + 139314069504z`. -/
def route12r40156 : Chain :=
  ⟨⟨94740573970, 139314069504⟩, 18,
    [⟨⟨52574287915, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39430715995, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨410736619, 603979776⟩, false, 26, 26⟩,
     ⟨⟨88719110875, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r40156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94740573970 139314069504 :=
  path (face J) hinv route12r40156 (by decide +kernel)

/-- Row (2,12), `t = 40325 + 59049z`: buyer `95139294994 + 139314069504z`. -/
def route12r40325 : Chain :=
  ⟨⟨95139294994, 139314069504⟩, 18,
    [⟨⟨16704841915, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨21142065547, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨16704841906, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13198887442, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r40325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95139294994 139314069504 :=
  path (face J) hinv route12r40325 (by decide +kernel)

/-- Row (2,12), `t = 40712 + 59049z`: buyer `96052342546 + 139314069504z`. -/
def route12r40712 : Chain :=
  ⟨⟨96052342546, 139314069504⟩, 18,
    [⟨⟨6662778283, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨26651113147, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r40712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96052342546 139314069504 :=
  path (face J) hinv route12r40712 (by decide +kernel)

/-- Row (2,12), `t = 40985 + 59049z`: buyer `96696430354 + 139314069504z`. -/
def route12r40985 : Chain :=
  ⟨⟨96696430354, 139314069504⟩, 18,
    [⟨⟨22637664532, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨90550658260, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨15091776379, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨26829824635, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r40985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96696430354 139314069504 :=
  path (face J) hinv route12r40985 (by decide +kernel)

/-- Row (2,12), `t = 41167 + 59049z`: buyer `97125822226 + 139314069504z`. -/
def route12r41167 : Chain :=
  ⟨⟨97125822226, 139314069504⟩, 18,
    [⟨⟨81949912498, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨12790231732, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨8526821131, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨26948965627, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r41167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97125822226 139314069504 :=
  path (face J) hinv route12r41167 (by decide +kernel)

/-- Row (2,12), `t = 41231 + 59049z`: buyer `97276817170 + 139314069504z`. -/
def route12r41231 : Chain :=
  ⟨⟨97276817170, 139314069504⟩, 18,
    [⟨⟨13495430674, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨45547078546, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r41231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97276817170 139314069504 :=
  path (face J) hinv route12r41231 (by decide +kernel)

/-- Row (2,12), `t = 41365 + 59049z`: buyer `97592962834 + 139314069504z`. -/
def route12r41365 : Chain :=
  ⟨⟨97592962834, 139314069504⟩, 18,
    [⟨⟨82344062386, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨20308935412, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6769645138, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r41365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97592962834 139314069504 :=
  path (face J) hinv route12r41365 (by decide +kernel)

/-- Row (2,12), `t = 41384 + 59049z`: buyer `97637789458 + 139314069504z`. -/
def route12r41384 : Chain :=
  ⟨⟨97637789458, 139314069504⟩, 18,
    [⟨⟨54182036683, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨60954791284, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r41384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97637789458 139314069504 :=
  path (face J) hinv route12r41384 (by decide +kernel)

/-- Row (2,12), `t = 41957 + 59049z`: buyer `98989666066 + 139314069504z`. -/
def route12r41957 : Chain :=
  ⟨⟨98989666066, 139314069504⟩, 18,
    [⟨⟨19553514283, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7724845099, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨21997703602, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨13733058043, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r41957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98989666066 139314069504 :=
  path (face J) hinv route12r41957 (by decide +kernel)

/-- Row (2,12), `t = 42077 + 59049z`: buyer `99272781586 + 139314069504z`. -/
def route12r42077 : Chain :=
  ⟨⟨99272781586, 139314069504⟩, 18,
    [⟨⟨17430611851, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨27544670587, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r42077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99272781586 139314069504 :=
  path (face J) hinv route12r42077 (by decide +kernel)

/-- Row (2,12), `t = 42182 + 59049z`: buyer `99520507666 + 139314069504z`. -/
def route12r42182 : Chain :=
  ⟨⟨99520507666, 139314069504⟩, 18,
    [⟨⟨55226811547, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r42182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99520507666 139314069504 :=
  path (face J) hinv route12r42182 (by decide +kernel)

/-- Row (2,12), `t = 42210 + 59049z`: buyer `99586567954 + 139314069504z`. -/
def route12r42210 : Chain :=
  ⟨⟨99586567954, 139314069504⟩, 18,
    [⟨⟨27631735156, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨863491627, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨20723801131, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨69942829618, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r42210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99586567954 139314069504 :=
  path (face J) hinv route12r42210 (by decide +kernel)

/-- Row (2,12), `t = 42229 + 59049z`: buyer `99631394578 + 139314069504z`. -/
def route12r42229 : Chain :=
  ⟨⟨99631394578, 139314069504⟩, 18,
    [⟨⟨84063989170, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨69974312779, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨15549847291, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨55288345906, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99631394578 139314069504 :=
  path (face J) hinv route12r42229 (by decide +kernel)

/-- Row (2,12), `t = 42312 + 59049z`: buyer `99827216146 + 139314069504z`. -/
def route12r42312 : Chain :=
  ⟨⟨99827216146, 139314069504⟩, 18,
    [⟨⟨88735303243, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨31160819476, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨55397012914, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨308108692, 429981696⟩, false, 16, 16⟩,
     ⟨⟨93482459380, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r42312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99827216146 139314069504 :=
  path (face J) hinv route12r42312 (by decide +kernel)

/-- Row (2,12), `t = 42321 + 59049z`: buyer `99848449810 + 139314069504z`. -/
def route12r42321 : Chain :=
  ⟨⟨99848449810, 139314069504⟩, 18,
    [⟨⟨88754177611, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨83113194034, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨19723150603, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨55408796146, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13852199035, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r42321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99848449810 139314069504 :=
  path (face J) hinv route12r42321 (by decide +kernel)

/-- Row (2,12), `t = 42364 + 59049z`: buyer `99949899538 + 139314069504z`. -/
def route12r42364 : Chain :=
  ⟨⟨99949899538, 139314069504⟩, 18,
    [⟨⟨55465093531, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r42364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99949899538 139314069504 :=
  path (face J) hinv route12r42364 (by decide +kernel)

/-- Row (2,12), `t = 42455 + 59049z`: buyer `100164595474 + 139314069504z`. -/
def route12r42455 : Chain :=
  ⟨⟨100164595474, 139314069504⟩, 18,
    [⟨⟨55584234523, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r42455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100164595474 139314069504 :=
  path (face J) hinv route12r42455 (by decide +kernel)

/-- Row (2,12), `t = 42496 + 59049z`: buyer `100261326610 + 139314069504z`. -/
def route12r42496 : Chain :=
  ⟨⟨100261326610, 139314069504⟩, 18,
    [⟨⟨84595494322, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨13909478356, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2608027156, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨17604183547, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r42496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100261326610 139314069504 :=
  path (face J) hinv route12r42496 (by decide +kernel)

/-- Row (2,12), `t = 42546 + 59049z`: buyer `100379291410 + 139314069504z`. -/
def route12r42546 : Chain :=
  ⟨⟨100379291410, 139314069504⟩, 18,
    [⟨⟨89226036811, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨55703375515, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r42546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100379291410 139314069504 :=
  path (face J) hinv route12r42546 (by decide +kernel)

/-- Row (2,12), `t = 42593 + 59049z`: buyer `100490178322 + 139314069504z`. -/
def route12r42593 : Chain :=
  ⟨⟨100490178322, 139314069504⟩, 18,
    [⟨⟨11762910676, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨55764909874, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100490178322 139314069504 :=
  path (face J) hinv route12r42593 (by decide +kernel)

/-- Row (2,12), `t = 42613 + 59049z`: buyer `100537364242 + 139314069504z`. -/
def route12r42613 : Chain :=
  ⟨⟨100537364242, 139314069504⟩, 18,
    [⟨⟨17652651058, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨310300507, 429981696⟩, true, 16, 16⟩,
     ⟨⟨27895547314, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨55791094708, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100537364242 139314069504 :=
  path (face J) hinv route12r42613 (by decide +kernel)

/-- Row (2,12), `t = 42704 + 59049z`: buyer `100752060178 + 139314069504z`. -/
def route12r42704 : Chain :=
  ⟨⟨100752060178, 139314069504⟩, 18,
    [⟨⟨85009550770, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨23587130683, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨349833547, 483729408⟩, false, 13, 13⟩,
     ⟨⟨55910235700, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100752060178 139314069504 :=
  path (face J) hinv route12r42704 (by decide +kernel)

/-- Row (2,12), `t = 42713 + 59049z`: buyer `100773293842 + 139314069504z`. -/
def route12r42713 : Chain :=
  ⟨⟨100773293842, 139314069504⟩, 18,
    [⟨⟨27961009435, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨29158939, 40310784⟩, false, 11, 11⟩,
     ⟨⟨26541114427, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r42713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100773293842 139314069504 :=
  path (face J) hinv route12r42713 (by decide +kernel)

/-- Row (2,12), `t = 42748 + 59049z`: buyer `100855869202 + 139314069504z`. -/
def route12r42748 : Chain :=
  ⟨⟨100855869202, 139314069504⟩, 18,
    [⟨⟨55967842324, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17708575186, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨83951763499, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r42748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100855869202 139314069504 :=
  path (face J) hinv route12r42748 (by decide +kernel)

/-- Row (2,12), `t = 42795 + 59049z`: buyer `100966756114 + 139314069504z`. -/
def route12r42795 : Chain :=
  ⟨⟨100966756114, 139314069504⟩, 18,
    [⟨⟨8864022484, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨39888101323, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨47274786676, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨56029376692, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100966756114 139314069504 :=
  path (face J) hinv route12r42795 (by decide +kernel)

/-- Row (2,12), `t = 42886 + 59049z`: buyer `101181452050 + 139314069504z`. -/
def route12r42886 : Chain :=
  ⟨⟨101181452050, 139314069504⟩, 18,
    [⟨⟨26648612884, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨21055694194, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨56148517684, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101181452050 139314069504 :=
  path (face J) hinv route12r42886 (by decide +kernel)

/-- Row (2,12), `t = 42910 + 59049z`: buyer `101238075154 + 139314069504z`. -/
def route12r42910 : Chain :=
  ⟨⟨101238075154, 139314069504⟩, 18,
    [⟨⟨56179939474, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨56179939483, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101238075154 139314069504 :=
  path (face J) hinv route12r42910 (by decide +kernel)

/-- Row (2,12), `t = 42977 + 59049z`: buyer `101396147986 + 139314069504z`. -/
def route12r42977 : Chain :=
  ⟨⟨101396147986, 139314069504⟩, 18,
    [⟨⟨31650558004, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨56267658676, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r42977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101396147986 139314069504 :=
  path (face J) hinv route12r42977 (by decide +kernel)

/-- Row (2,12), `t = 43456 + 59049z`: buyer `102526250770 + 139314069504z`. -/
def route12r43456 : Chain :=
  ⟨⟨102526250770, 139314069504⟩, 18,
    [⟨⟨40504197835, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨56894785435, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r43456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102526250770 139314069504 :=
  path (face J) hinv route12r43456 (by decide +kernel)

/-- Row (2,12), `t = 43485 + 59049z`: buyer `102594670354 + 139314069504z`. -/
def route12r43485 : Chain :=
  ⟨⟨102594670354, 139314069504⟩, 18,
    [⟨⟨40531227787, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨28466376724, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨85399129972, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨22798815634, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r43485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102594670354 139314069504 :=
  path (face J) hinv route12r43485 (by decide +kernel)

/-- Row (2,12), `t = 43668 + 59049z`: buyer `103026421522 + 139314069504z`. -/
def route12r43668 : Chain :=
  ⟨⟨103026421522, 139314069504⟩, 18,
    [⟨⟨86928543154, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨28586172331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨72358748722, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r43668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103026421522 139314069504 :=
  path (face J) hinv route12r43668 (by decide +kernel)

/-- Row (2,12), `t = 44047 + 59049z`: buyer `103920594706 + 139314069504z`. -/
def route12r44047 : Chain :=
  ⟨⟨103920594706, 139314069504⟩, 18,
    [⟨⟨57668547259, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r44047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103920594706 139314069504 :=
  path (face J) hinv route12r44047 (by decide +kernel)

/-- Row (2,12), `t = 44260 + 59049z`: buyer `104423124754 + 139314069504z`. -/
def route12r44260 : Chain :=
  ⟨⟨104423124754, 139314069504⟩, 18,
    [⟨⟨18334924507, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨3437798347, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3621713428, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨28973707867, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r44260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104423124754 139314069504 :=
  path (face J) hinv route12r44260 (by decide +kernel)

/-- Row (2,12), `t = 44298 + 59049z`: buyer `104512778002 + 139314069504z`. -/
def route12r44298 : Chain :=
  ⟨⟨104512778002, 139314069504⟩, 18,
    [⟨⟨43497875188, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨57997166923, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨65246812786, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r44298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104512778002 139314069504 :=
  path (face J) hinv route12r44298 (by decide +kernel)

/-- Row (2,12), `t = 44411 + 59049z`: buyer `104779378450 + 139314069504z`. -/
def route12r44411 : Chain :=
  ⟨⟨104779378450, 139314069504⟩, 18,
    [⟨⟨58145111218, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨58145111227, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r44411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104779378450 139314069504 :=
  path (face J) hinv route12r44411 (by decide +kernel)

/-- Row (2,12), `t = 44434 + 59049z`: buyer `104833642258 + 139314069504z`. -/
def route12r44434 : Chain :=
  ⟨⟨104833642258, 139314069504⟩, 18,
    [⟨⟨58175223787, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r44434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104833642258 139314069504 :=
  path (face J) hinv route12r44434 (by decide +kernel)

/-- Row (2,12), `t = 44533 + 59049z`: buyer `105067212562 + 139314069504z`. -/
def route12r44533 : Chain :=
  ⟨⟨105067212562, 139314069504⟩, 18,
    [⟨⟨29152419355, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r44533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105067212562 139314069504 :=
  path (face J) hinv route12r44533 (by decide +kernel)

/-- Row (2,12), `t = 44707 + 59049z`: buyer `105477730066 + 139314069504z`. -/
def route12r44707 : Chain :=
  ⟨⟨105477730066, 139314069504⟩, 18,
    [⟨⟨88996834738, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨16462306900, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7316580907, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨651097099, 859963392⟩, false, 17, 17⟩,
     ⟨⟨58532646763, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r44707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105477730066 139314069504 :=
  path (face J) hinv route12r44707 (by decide +kernel)

/-- Row (2,12), `t = 44776 + 59049z`: buyer `105640521490 + 139314069504z`. -/
def route12r44776 : Chain :=
  ⟨⟨105640521490, 139314069504⟩, 18,
    [⟨⟨14655746107, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨87934476628, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨8356330315, 11019960576⟩, false, 8, 8⟩,
     ⟨⟨18548678674, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨58622984434, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r44776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105640521490 139314069504 :=
  path (face J) hinv route12r44776 (by decide +kernel)

/-- Row (2,12), `t = 44798 + 59049z`: buyer `105692426002 + 139314069504z`. -/
def route12r44798 : Chain :=
  ⟨⟨105692426002, 139314069504⟩, 18,
    [⟨⟨58651787755, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r44798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105692426002 139314069504 :=
  path (face J) hinv route12r44798 (by decide +kernel)

/-- Row (2,12), `t = 45031 + 59049z`: buyer `106242141970 + 139314069504z`. -/
def route12r45031 : Chain :=
  ⟨⟨106242141970, 139314069504⟩, 18,
    [⟨⟨89641807282, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨55962938971, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨44217630811, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨99489669364, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨18654313330, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨29478420532, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r45031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106242141970 139314069504 :=
  path (face J) hinv route12r45031 (by decide +kernel)

/-- Row (2,12), `t = 45115 + 59049z`: buyer `106440322834 + 139314069504z`. -/
def route12r45115 : Chain :=
  ⟨⟨106440322834, 139314069504⟩, 18,
    [⟨⟨42050497906, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨11075028283, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨59066817364, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r45115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106440322834 139314069504 :=
  path (face J) hinv route12r45115 (by decide +kernel)

/-- Row (2,12), `t = 45122 + 59049z`: buyer `106456837906 + 139314069504z`. -/
def route12r45122 : Chain :=
  ⟨⟨106456837906, 139314069504⟩, 18,
    [⟨⟨29537991019, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨23657075083, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨21028511188, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3692248948, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨29537991028, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r45122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106456837906 139314069504 :=
  path (face J) hinv route12r45122 (by decide +kernel)

/-- Row (2,12), `t = 45172 + 59049z`: buyer `106574802706 + 139314069504z`. -/
def route12r45172 : Chain :=
  ⟨⟨106574802706, 139314069504⟩, 18,
    [⟨⟨89922489778, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨29570722066, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r45172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106574802706 139314069504 :=
  path (face J) hinv route12r45172 (by decide +kernel)

/-- Row (2,12), `t = 45206 + 59049z`: buyer `106655018770 + 139314069504z`. -/
def route12r45206 : Chain :=
  ⟨⟨106655018770, 139314069504⟩, 18,
    [⟨⟨28090210699, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨24969076210, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨59185958356, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r45206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106655018770 139314069504 :=
  path (face J) hinv route12r45206 (by decide +kernel)

/-- Row (2,12), `t = 45388 + 59049z`: buyer `107084410642 + 139314069504z`. -/
def route12r45388 : Chain :=
  ⟨⟨107084410642, 139314069504⟩, 18,
    [⟨⟨59424240331, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14856060043, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨59424240340, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r45388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107084410642 139314069504 :=
  path (face J) hinv route12r45388 (by decide +kernel)

/-- Row (2,12), `t = 45412 + 59049z`: buyer `107141033746 + 139314069504z`. -/
def route12r45412 : Chain :=
  ⟨⟨107141033746, 139314069504⟩, 18,
    [⟨⟨59455662139, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18812143099, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r45412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107141033746 139314069504 :=
  path (face J) hinv route12r45412 (by decide +kernel)

/-- Row (2,12), `t = 45479 + 59049z`: buyer `107299106578 + 139314069504z`. -/
def route12r45479 : Chain :=
  ⟨⟨107299106578, 139314069504⟩, 18,
    [⟨⟨59543381323, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨441560107, 573308928⟩, true, 18, 18⟩,
     ⟨⟨1395548020, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨59543381332, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r45479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107299106578 139314069504 :=
  path (face J) hinv route12r45479 (by decide +kernel)

/-- Row (2,12), `t = 45570 + 59049z`: buyer `107513802514 + 139314069504z`. -/
def route12r45570 : Chain :=
  ⟨⟨107513802514, 139314069504⟩, 18,
    [⟨⟨95567824459, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨29831260852, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11186722747, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨59662522324, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r45570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107513802514 139314069504 :=
  path (face J) hinv route12r45570 (by decide +kernel)

/-- Row (2,12), `t = 45577 + 59049z`: buyer `107530317586 + 139314069504z`. -/
def route12r45577 : Chain :=
  ⟨⟨107530317586, 139314069504⟩, 18,
    [⟨⟨16782661972, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7080185620, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨22376882674, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨29835843508, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r45577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107530317586 139314069504 :=
  path (face J) hinv route12r45577 (by decide +kernel)

/-- Row (2,12), `t = 45628 + 59049z`: buyer `107650641682 + 139314069504z`. -/
def route12r45628 : Chain :=
  ⟨⟨107650641682, 139314069504⟩, 18,
    [⟨⟨21264324283, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨29869229044, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2990295604, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨29869229179, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨29869229170, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r45628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107650641682 139314069504 :=
  path (face J) hinv route12r45628 (by decide +kernel)

/-- Row (2,12), `t = 45661 + 59049z`: buyer `107728498450 + 139314069504z`. -/
def route12r45661 : Chain :=
  ⟨⟨107728498450, 139314069504⟩, 18,
    [⟨⟨59781663307, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨59781663316, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r45661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107728498450 139314069504 :=
  path (face J) hinv route12r45661 (by decide +kernel)

/-- Row (2,12), `t = 45685 + 59049z`: buyer `107785121554 + 139314069504z`. -/
def route12r45685 : Chain :=
  ⟨⟨107785121554, 139314069504⟩, 18,
    [⟨⟨59813085106, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨59813085115, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r45685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107785121554 139314069504 :=
  path (face J) hinv route12r45685 (by decide +kernel)

/-- Row (2,12), `t = 45901 + 59049z`: buyer `108294729490 + 139314069504z`. -/
def route12r45901 : Chain :=
  ⟨⟨108294729490, 139314069504⟩, 18,
    [⟨⟨91373678002, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨90143821963, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨5633988850, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨30047940658, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r45901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108294729490 139314069504 :=
  path (face J) hinv route12r45901 (by decide +kernel)

/-- Row (2,12), `t = 46069 + 59049z`: buyer `108691091218 + 139314069504z`. -/
def route12r46069 : Chain :=
  ⟨⟨108691091218, 139314069504⟩, 18,
    [⟨⟨32204767762, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨60315833899, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨90473750875, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r46069_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108691091218 139314069504 :=
  path (face J) hinv route12r46069 (by decide +kernel)

/-- Row (2,12), `t = 46174 + 59049z`: buyer `108938817298 + 139314069504z`. -/
def route12r46174 : Chain :=
  ⟨⟨108938817298, 139314069504⟩, 18,
    [⟨⟨7556663035, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨45339978187, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨9563901652, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨30226652146, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r46174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108938817298 139314069504 :=
  path (face J) hinv route12r46174 (by decide +kernel)

/-- Row (2,12), `t = 46231 + 59049z`: buyer `109073297170 + 139314069504z`. -/
def route12r46231 : Chain :=
  ⟨⟨109073297170, 139314069504⟩, 18,
    [⟨⟨38302831378, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨60527931067, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r46231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109073297170 139314069504 :=
  path (face J) hinv route12r46231 (by decide +kernel)

/-- Row (2,12), `t = 46322 + 59049z`: buyer `109287993106 + 139314069504z`. -/
def route12r46322 : Chain :=
  ⟨⟨109287993106, 139314069504⟩, 18,
    [⟨⟨60647072050, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5396937940, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨102341934100, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r46322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109287993106 139314069504 :=
  path (face J) hinv route12r46322 (by decide +kernel)

/-- Row (2,12), `t = 46355 + 59049z`: buyer `109365849874 + 139314069504z`. -/
def route12r46355 : Chain :=
  ⟨⟨109365849874, 139314069504⟩, 18,
    [⟨⟨30345138514, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r46355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109365849874 139314069504 :=
  path (face J) hinv route12r46355 (by decide +kernel)

/-- Row (2,12), `t = 46504 + 59049z`: buyer `109717384978 + 139314069504z`. -/
def route12r46504 : Chain :=
  ⟨⟨109717384978, 139314069504⟩, 18,
    [⟨⟨60885354034, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14448379915, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨60885354043, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r46504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109717384978 139314069504 :=
  path (face J) hinv route12r46504 (by decide +kernel)

/-- Row (2,12), `t = 46663 + 59049z`: buyer `110092513042 + 139314069504z`. -/
def route12r46663 : Chain :=
  ⟨⟨110092513042, 139314069504⟩, 18,
    [⟨⟨32620003858, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨45820142587, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨45820142578, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨339791707, 429981696⟩, true, 16, 16⟩,
     ⟨⟨61093523467, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r46663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110092513042 139314069504 :=
  path (face J) hinv route12r46663 (by decide +kernel)

/-- Row (2,12), `t = 46844 + 59049z`: buyer `110519545618 + 139314069504z`. -/
def route12r46844 : Chain :=
  ⟨⟨110519545618, 139314069504⟩, 18,
    [⟨⟨93250866610, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨61330496203, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29108028475, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r46844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110519545618 139314069504 :=
  path (face J) hinv route12r46844 (by decide +kernel)

/-- Row (2,12), `t = 46959 + 59049z`: buyer `110790864658 + 139314069504z`. -/
def route12r46959 : Chain :=
  ⟨⟨110790864658, 139314069504⟩, 18,
    [⟨⟨61481059003, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24620192146, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r46959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110790864658 139314069504 :=
  path (face J) hinv route12r46959 (by decide +kernel)

/-- Row (2,12), `t = 47003 + 59049z`: buyer `110894673682 + 139314069504z`. -/
def route12r47003 : Chain :=
  ⟨⟨110894673682, 139314069504⟩, 18,
    [⟨⟨34615499410, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨7692333202, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨513401266, 644972544⟩, false, 15, 15⟩,
     ⟨⟨34615499419, 43486543872⟩, true, 29, 29⟩], 18⟩

theorem row12r47003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110894673682 139314069504 :=
  path (face J) hinv route12r47003 (by decide +kernel)

/-- Row (2,12), `t = 47035 + 59049z`: buyer `110970171154 + 139314069504z`. -/
def route12r47035 : Chain :=
  ⟨⟨110970171154, 139314069504⟩, 18,
    [⟨⟨30790280683, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r47035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110970171154 139314069504 :=
  path (face J) hinv route12r47035 (by decide +kernel)

/-- Row (2,12), `t = 47278 + 59049z`: buyer `111543480082 + 139314069504z`. -/
def route12r47278 : Chain :=
  ⟨⟨111543480082, 139314069504⟩, 18,
    [⟨⟨94114811314, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨7737338386, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨61898707252, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨61898707090, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r47278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111543480082 139314069504 :=
  path (face J) hinv route12r47278 (by decide +kernel)

/-- Row (2,12), `t = 47368 + 59049z`: buyer `111755816722 + 139314069504z`. -/
def route12r47368 : Chain :=
  ⟨⟨111755816722, 139314069504⟩, 18,
    [⟨⟨94293970354, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨26163227323, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5814050482, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨62016538843, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r47368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111755816722 139314069504 :=
  path (face J) hinv route12r47368 (by decide +kernel)

/-- Row (2,12), `t = 47414 + 59049z`: buyer `111864344338 + 139314069504z`. -/
def route12r47414 : Chain :=
  ⟨⟨111864344338, 139314069504⟩, 18,
    [⟨⟨15519190987, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨21578770, 26873856⟩, false, 12, 12⟩,
     ⟨⟨9820738036, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨104754539188, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r47414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111864344338 139314069504 :=
  path (face J) hinv route12r47414 (by decide +kernel)

/-- Row (2,12), `t = 47599 + 59049z`: buyer `112300814098 + 139314069504z`. -/
def route12r47599 : Chain :=
  ⟨⟨112300814098, 139314069504⟩, 18,
    [⟨⟨93478460500, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨973734004, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨16637157451, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨3697146100, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨19718112763, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r47599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112300814098 139314069504 :=
  path (face J) hinv route12r47599 (by decide +kernel)

/-- Row (2,12), `t = 47683 + 59049z`: buyer `112498994962 + 139314069504z`. -/
def route12r47683 : Chain :=
  ⟨⟨112498994962, 139314069504⟩, 18,
    [⟨⟨15607237492, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26337213298, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨1041657355, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨70232568715, 86973087744⟩, true, 30, 30⟩], 18⟩

theorem row12r47683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112498994962 139314069504 :=
  path (face J) hinv route12r47683 (by decide +kernel)

/-- Row (2,12), `t = 47945 + 59049z`: buyer `113117130514 + 139314069504z`. -/
def route12r47945 : Chain :=
  ⟨⟨113117130514, 139314069504⟩, 18,
    [⟨⟨31385985643, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1862010379, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨70618467700, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r47945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113117130514 139314069504 :=
  path (face J) hinv route12r47945 (by decide +kernel)

/-- Row (2,12), `t = 48005 + 59049z`: buyer `113258688274 + 139314069504z`. -/
def route12r48005 : Chain :=
  ⟨⟨113258688274, 139314069504⟩, 18,
    [⟨⟨62850525787, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r48005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113258688274 139314069504 :=
  path (face J) hinv route12r48005 (by decide +kernel)

/-- Row (2,12), `t = 48097 + 59049z`: buyer `113475743506 + 139314069504z`. -/
def route12r48097 : Chain :=
  ⟨⟨113475743506, 139314069504⟩, 18,
    [⟨⟨62970976018, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r48097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113475743506 139314069504 :=
  path (face J) hinv route12r48097 (by decide +kernel)

/-- Row (2,12), `t = 48187 + 59049z`: buyer `113688080146 + 139314069504z`. -/
def route12r48187 : Chain :=
  ⟨⟨113688080146, 139314069504⟩, 18,
    [⟨⟨63088807771, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r48187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113688080146 139314069504 :=
  path (face J) hinv route12r48187 (by decide +kernel)

/-- Row (2,12), `t = 48358 + 59049z`: buyer `114091519762 + 139314069504z`. -/
def route12r48358 : Chain :=
  ⟨⟨114091519762, 139314069504⟩, 18,
    [⟨⟨7914086011, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15828172075, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨31656344050, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨106840161163, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r48358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114091519762 139314069504 :=
  path (face J) hinv route12r48358 (by decide +kernel)

/-- Row (2,12), `t = 48369 + 59049z`: buyer `114117472018 + 139314069504z`. -/
def route12r48369 : Chain :=
  ⟨⟨114117472018, 139314069504⟩, 18,
    [⟨⟨101437752907, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨63327089755, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r48369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114117472018 139314069504 :=
  path (face J) hinv route12r48369 (by decide +kernel)

/-- Row (2,12), `t = 48436 + 59049z`: buyer `114275544850 + 139314069504z`. -/
def route12r48436 : Chain :=
  ⟨⟨114275544850, 139314069504⟩, 18,
    [⟨⟨63414808939, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3963425554, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1058106898, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨63414808948, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r48436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114275544850 139314069504 :=
  path (face J) hinv route12r48436 (by decide +kernel)

/-- Row (2,12), `t = 48461 + 59049z`: buyer `114334527250 + 139314069504z`. -/
def route12r48461 : Chain :=
  ⟨⟨114334527250, 139314069504⟩, 18,
    [⟨⟨63447539986, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r48461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114334527250 139314069504 :=
  path (face J) hinv route12r48461 (by decide +kernel)

/-- Row (2,12), `t = 48598 + 59049z`: buyer `114657750802 + 139314069504z`. -/
def route12r48598 : Chain :=
  ⟨⟨114657750802, 139314069504⟩, 18,
    [⟨⟨96742477234, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨15906726523, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨63626906098, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r48598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114657750802 139314069504 :=
  path (face J) hinv route12r48598 (by decide +kernel)

/-- Row (2,12), `t = 48673 + 59049z`: buyer `114834698002 + 139314069504z`. -/
def route12r48673 : Chain :=
  ⟨⟨114834698002, 139314069504⟩, 18,
    [⟨⟨31862549611, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26884026235, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r48673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114834698002 139314069504 :=
  path (face J) hinv route12r48673 (by decide +kernel)

/-- Row (2,12), `t = 48709 + 59049z`: buyer `114919632658 + 139314069504z`. -/
def route12r48709 : Chain :=
  ⟨⟨114919632658, 139314069504⟩, 18,
    [⟨⟨63772231915, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6725977588, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨30266899156, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨57459816370, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨23914586971, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r48709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114919632658 139314069504 :=
  path (face J) hinv route12r48709 (by decide +kernel)

/-- Row (2,12), `t = 48800 + 59049z`: buyer `115134328594 + 139314069504z`. -/
def route12r48800 : Chain :=
  ⟨⟨115134328594, 139314069504⟩, 18,
    [⟨⟨97144589746, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨26954172946, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨23959264843, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨63891372916, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r48800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115134328594 139314069504 :=
  path (face J) hinv route12r48800 (by decide +kernel)

/-- Row (2,12), `t = 48871 + 59049z`: buyer `115301838610 + 139314069504z`. -/
def route12r48871 : Chain :=
  ⟨⟨115301838610, 139314069504⟩, 18,
    [⟨⟨40490083243, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15996082267, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r48871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115301838610 139314069504 :=
  path (face J) hinv route12r48871 (by decide +kernel)

/-- Row (2,12), `t = 48962 + 59049z`: buyer `115516534546 + 139314069504z`. -/
def route12r48962 : Chain :=
  ⟨⟨115516534546, 139314069504⟩, 18,
    [⟨⟨97467076018, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨16025867515, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6760912843, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10141369291, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨64103470066, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r48962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115516534546 139314069504 :=
  path (face J) hinv route12r48962 (by decide +kernel)

/-- Row (2,12), `t = 49006 + 59049z`: buyer `115620343570 + 139314069504z`. -/
def route12r49006 : Chain :=
  ⟨⟨115620343570, 139314069504⟩, 18,
    [⟨⟨72181211275, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨475803883, 573308928⟩, true, 18, 18⟩,
     ⟨⟨64161076699, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r49006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115620343570 139314069504 :=
  path (face J) hinv route12r49006 (by decide +kernel)

/-- Row (2,12), `t = 49036 + 59049z`: buyer `115691122450 + 139314069504z`. -/
def route12r49036 : Chain :=
  ⟨⟨115691122450, 139314069504⟩, 18,
    [⟨⟨32100176971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨40626786484, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r49036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115691122450 139314069504 :=
  path (face J) hinv route12r49036 (by decide +kernel)

/-- Row (2,12), `t = 49053 + 59049z`: buyer `115731230482 + 139314069504z`. -/
def route12r49053 : Chain :=
  ⟨⟨115731230482, 139314069504⟩, 18,
    [⟨⟨97648225714, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨54187828075, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨64222611058, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r49053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115731230482 139314069504 :=
  path (face J) hinv route12r49053 (by decide +kernel)

/-- Row (2,12), `t = 49057 + 59049z`: buyer `115740667666 + 139314069504z`. -/
def route12r49057 : Chain :=
  ⟨⟨115740667666, 139314069504⟩, 18,
    [⟨⟨72256329010, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨16056962002, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20322092539, 24461180928⟩, false, 25, 25⟩], 18⟩

theorem row12r49057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115740667666 139314069504 :=
  path (face J) hinv route12r49057 (by decide +kernel)

/-- Row (2,12), `t = 49417 + 59049z`: buyer `116590014226 + 139314069504z`. -/
def route12r49417 : Chain :=
  ⟨⟨116590014226, 139314069504⟩, 18,
    [⟨⟨98372824498, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨54589928923, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨16174793755, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r49417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116590014226 139314069504 :=
  path (face J) hinv route12r49417 (by decide +kernel)

/-- Row (2,12), `t = 49721 + 59049z`: buyer `117307240210 + 139314069504z`. -/
def route12r49721 : Chain :=
  ⟨⟨117307240210, 139314069504⟩, 18,
    [⟨⟨8137148059, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨27462874708, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r49721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117307240210 139314069504 :=
  path (face J) hinv route12r49721 (by decide +kernel)

/-- Row (2,12), `t = 49867 + 59049z`: buyer `117651697426 + 139314069504z`. -/
def route12r49867 : Chain :=
  ⟨⟨117651697426, 139314069504⟩, 18,
    [⟨⟨61972910578, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨41315273650, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨1089367570, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨16322083444, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r49867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117651697426 139314069504 :=
  path (face J) hinv route12r49867 (by decide +kernel)

/-- Row (2,12), `t = 49984 + 59049z`: buyer `117927735058 + 139314069504z`. -/
def route12r49984 : Chain :=
  ⟨⟨117927735058, 139314069504⟩, 18,
    [⟨⟨27608139163, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1941197275, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨20706104395, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨65441515051, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r49984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117927735058 139314069504 :=
  path (face J) hinv route12r49984 (by decide +kernel)

/-- Row (2,12), `t = 50046 + 59049z`: buyer `118074011410 + 139314069504z`. -/
def route12r50046 : Chain :=
  ⟨⟨118074011410, 139314069504⟩, 18,
    [⟨⟨46646523019, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨9839500948, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨7004879092, 8264970432⟩, false, 6, 6⟩,
     ⟨⟨34984892251, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨65522687986, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24571007947, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨26238669202, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r50046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118074011410 139314069504 :=
  path (face J) hinv route12r50046 (by decide +kernel)

/-- Row (2,12), `t = 50140 + 59049z`: buyer `118295785234 + 139314069504z`. -/
def route12r50140 : Chain :=
  ⟨⟨118295785234, 139314069504⟩, 18,
    [⟨⟨18462869083, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨32822878420, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16411439188, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r50140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118295785234 139314069504 :=
  path (face J) hinv route12r50140 (by decide +kernel)

/-- Row (2,12), `t = 50257 + 59049z`: buyer `118571822866 + 139314069504z`. -/
def route12r50257 : Chain :=
  ⟨⟨118571822866, 139314069504⟩, 18,
    [⟨⟨37011902635, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4626487828, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4112433586, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨65798938027, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r50257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118571822866 139314069504 :=
  path (face J) hinv route12r50257 (by decide +kernel)

/-- Row (2,12), `t = 50262 + 59049z`: buyer `118583619346 + 139314069504z`. -/
def route12r50262 : Chain :=
  ⟨⟨118583619346, 139314069504⟩, 18,
    [⟨⟨3293989426, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨9881968276, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨111046754674, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨65805484276, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37015585012, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨26351915410, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r50262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118583619346 139314069504 :=
  path (face J) hinv route12r50262 (by decide +kernel)

/-- Row (2,12), `t = 50308 + 59049z`: buyer `118692146962 + 139314069504z`. -/
def route12r50308 : Chain :=
  ⟨⟨118692146962, 139314069504⟩, 18,
    [⟨⟨35168043538, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨32932854667, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨74098923058, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨3297004084, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨32932854676, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r50308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118692146962 139314069504 :=
  path (face J) hinv route12r50308 (by decide +kernel)

/-- Row (2,12), `t = 50356 + 59049z`: buyer `118805393170 + 139314069504z`. -/
def route12r50356 : Chain :=
  ⟨⟨118805393170, 139314069504⟩, 18,
    [⟨⟨32964276475, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r50356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118805393170 139314069504 :=
  path (face J) hinv route12r50356 (by decide +kernel)

/-- Row (2,12), `t = 50392 + 59049z`: buyer `118890327826 + 139314069504z`. -/
def route12r50392 : Chain :=
  ⟨⟨118890327826, 139314069504⟩, 18,
    [⟨⟨65975685643, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3479186548, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨65975685652, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r50392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118890327826 139314069504 :=
  path (face J) hinv route12r50392 (by decide +kernel)

/-- Row (2,12), `t = 50413 + 59049z`: buyer `118939873042 + 139314069504z`. -/
def route12r50413 : Chain :=
  ⟨⟨118939873042, 139314069504⟩, 18,
    [⟨⟨74253577195, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6187798036, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1740318292, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨16500794932, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r50413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118939873042 139314069504 :=
  path (face J) hinv route12r50413 (by decide +kernel)

/-- Row (2,12), `t = 50581 + 59049z`: buyer `119336234770 + 139314069504z`. -/
def route12r50581 : Chain :=
  ⟨⟨119336234770, 139314069504⟩, 18,
    [⟨⟨100689948082, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨37250511931, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨18625256011, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨33111566164, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r50581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119336234770 139314069504 :=
  path (face J) hinv route12r50581 (by decide +kernel)

/-- Row (2,12), `t = 50621 + 59049z`: buyer `119430606610 + 139314069504z`. -/
def route12r50621 : Chain :=
  ⟨⟨119430606610, 139314069504⟩, 18,
    [⟨⟨41939966107, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨66275501995, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r50621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119430606610 139314069504 :=
  path (face J) hinv route12r50621 (by decide +kernel)

/-- Row (2,12), `t = 50945 + 59049z`: buyer `120195018514 + 139314069504z`. -/
def route12r50945 : Chain :=
  ⟨⟨120195018514, 139314069504⟩, 18,
    [⟨⟨101414546866, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨37518579163, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8337462130, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨33349848148, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r50945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120195018514 139314069504 :=
  path (face J) hinv route12r50945 (by decide +kernel)

/-- Row (2,12), `t = 51029 + 59049z`: buyer `120393199378 + 139314069504z`. -/
def route12r51029 : Chain :=
  ⟨⟨120393199378, 139314069504⟩, 18,
    [⟨⟨23781372715, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15854248459, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨26754044338, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨2642374747, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨66809672596, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r51029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120393199378 139314069504 :=
  path (face J) hinv route12r51029 (by decide +kernel)

/-- Row (2,12), `t = 51211 + 59049z`: buyer `120822591250 + 139314069504z`. -/
def route12r51211 : Chain :=
  ⟨⟨120822591250, 139314069504⟩, 18,
    [⟨⟨37714474450, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨33523976980, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨67047954580, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r51211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120822591250 139314069504 :=
  path (face J) hinv route12r51211 (by decide +kernel)

/-- Row (2,12), `t = 51236 + 59049z`: buyer `120881573650 + 139314069504z`. -/
def route12r51236 : Chain :=
  ⟨⟨120881573650, 139314069504⟩, 18,
    [⟨⟨67080685618, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26862571954, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨14149832050, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨113198656987, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r51236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120881573650 139314069504 :=
  path (face J) hinv route12r51236 (by decide +kernel)

/-- Row (2,12), `t = 51393 + 59049z`: buyer `121251983122 + 139314069504z`. -/
def route12r51393 : Chain :=
  ⟨⟨121251983122, 139314069504⟩, 18,
    [⟨⟨107779540555, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨3154042324, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨67286236564, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r51393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121251983122 139314069504 :=
  path (face J) hinv route12r51393 (by decide +kernel)

/-- Row (2,12), `t = 51607 + 59049z`: buyer `121756872466 + 139314069504z`. -/
def route12r51607 : Chain :=
  ⟨⟨121756872466, 139314069504⟩, 18,
    [⟨⟨50674810708, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨38006107723, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨118903195, 136048896⟩, true, 8, 8⟩,
     ⟨⟨4222900891, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨16891603570, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r51607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121756872466 139314069504 :=
  path (face J) hinv route12r51607 (by decide +kernel)

/-- Row (2,12), `t = 51737 + 59049z`: buyer `122063580946 + 139314069504z`. -/
def route12r51737 : Chain :=
  ⟨⟨122063580946, 139314069504⟩, 18,
    [⟨⟨64296865684, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨67736615698, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r51737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122063580946 139314069504 :=
  path (face J) hinv route12r51737 (by decide +kernel)

/-- Row (2,12), `t = 51947 + 59049z`: buyer `122559033106 + 139314069504z`. -/
def route12r51947 : Chain :=
  ⟨⟨122559033106, 139314069504⟩, 18,
    [⟨⟨34005778219, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27235340722, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨1513074475, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨32278922299, 36691771392⟩, false, 24, 24⟩], 18⟩

theorem row12r51947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122559033106 139314069504 :=
  path (face J) hinv route12r51947 (by decide +kernel)

/-- Row (2,12), `t = 52088 + 59049z`: buyer `122891693842 + 139314069504z`. -/
def route12r52088 : Chain :=
  ⟨⟨122891693842, 139314069504⟩, 18,
    [⟨⟨2697211387, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨34098079762, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r52088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122891693842 139314069504 :=
  path (face J) hinv route12r52088 (by decide +kernel)

/-- Row (2,12), `t = 52101 + 59049z`: buyer `122922364690 + 139314069504z`. -/
def route12r52101 : Chain :=
  ⟨⟨122922364690, 139314069504⟩, 18,
    [⟨⟨43166152756, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨57554870347, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨68213179666, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r52101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122922364690 139314069504 :=
  path (face J) hinv route12r52101 (by decide +kernel)

/-- Row (2,12), `t = 52244 + 59049z`: buyer `123259744018 + 139314069504z`. -/
def route12r52244 : Chain :=
  ⟨⟨123259744018, 139314069504⟩, 18,
    [⟨⟨51300300916, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨17100100306, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r52244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123259744018 139314069504 :=
  path (face J) hinv route12r52244 (by decide +kernel)

/-- Row (2,12), `t = 52283 + 59049z`: buyer `123351756562 + 139314069504z`. -/
def route12r52283 : Chain :=
  ⟨⟨123351756562, 139314069504⟩, 18,
    [⟨⟨21658470283, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨68451461650, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r52283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123351756562 139314069504 :=
  path (face J) hinv route12r52283 (by decide +kernel)

/-- Row (2,12), `t = 52540 + 59049z`: buyer `123958095634 + 139314069504z`. -/
def route12r52540 : Chain :=
  ⟨⟨123958095634, 139314069504⟩, 18,
    [⟨⟨65294799346, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨34393968379, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r52540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123958095634 139314069504 :=
  path (face J) hinv route12r52540 (by decide +kernel)

/-- Row (2,12), `t = 52608 + 59049z`: buyer `124118527762 + 139314069504z`. -/
def route12r52608 : Chain :=
  ⟨⟨124118527762, 139314069504⟩, 18,
    [⟨⟨51657723892, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨18387930043, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨87172409035, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨9817969483, 11019960576⟩, false, 8, 8⟩,
     ⟨⟨17219241298, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r52608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124118527762 139314069504 :=
  path (face J) hinv route12r52608 (by decide +kernel)

/-- Row (2,12), `t = 52631 + 59049z`: buyer `124172791570 + 139314069504z`. -/
def route12r52631 : Chain :=
  ⟨⟨124172791570, 139314069504⟩, 18,
    [⟨⟨98111835316, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨34453538875, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r52631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124172791570 139314069504 :=
  path (face J) hinv route12r52631 (by decide +kernel)

/-- Row (2,12), `t = 52759 + 59049z`: buyer `124474781458 + 139314069504z`. -/
def route12r52759 : Chain :=
  ⟨⟨124474781458, 139314069504⟩, 18,
    [⟨⟨19427248315, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨69074660530, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8195870386, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨69074660683, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r52759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124474781458 139314069504 :=
  path (face J) hinv route12r52759 (by decide +kernel)

/-- Row (2,12), `t = 52904 + 59049z`: buyer `124816879378 + 139314069504z`. -/
def route12r52904 : Chain :=
  ⟨⟨124816879378, 139314069504⟩, 18,
    [⟨⟨34632250354, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨34632250363, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r52904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124816879378 139314069504 :=
  path (face J) hinv route12r52904 (by decide +kernel)

/-- Row (2,12), `t = 53086 + 59049z`: buyer `125246271250 + 139314069504z`. -/
def route12r53086 : Chain :=
  ⟨⟨125246271250, 139314069504⟩, 18,
    [⟨⟨43982229682, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨29321486452, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨34751391355, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r53086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125246271250 139314069504 :=
  path (face J) hinv route12r53086 (by decide +kernel)

/-- Row (2,12), `t = 53123 + 59049z`: buyer `125333565202 + 139314069504z`. -/
def route12r53123 : Chain :=
  ⟨⟨125333565202, 139314069504⟩, 18,
    [⟨⟨78245127730, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2173475755, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨69551224651, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r53123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125333565202 139314069504 :=
  path (face J) hinv route12r53123 (by decide +kernel)

/-- Row (2,12), `t = 53145 + 59049z`: buyer `125385469714 + 139314069504z`. -/
def route12r53145 : Chain :=
  ⟨⟨125385469714, 139314069504⟩, 18,
    [⟨⟨105793990066, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨69580027963, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨88062222898, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r53145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125385469714 139314069504 :=
  path (face J) hinv route12r53145 (by decide +kernel)

/-- Row (2,12), `t = 53305 + 59049z`: buyer `125762957074 + 139314069504z`. -/
def route12r53305 : Chain :=
  ⟨⟨125762957074, 139314069504⟩, 18,
    [⟨⟨52342129972, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨69789506635, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r53305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125762957074 139314069504 :=
  path (face J) hinv route12r53305 (by decide +kernel)

/-- Row (2,12), `t = 53309 + 59049z`: buyer `125772394258 + 139314069504z`. -/
def route12r53309 : Chain :=
  ⟨⟨125772394258, 139314069504⟩, 18,
    [⟨⟨34897371796, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19629771634, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨88333972372, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r53309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125772394258 139314069504 :=
  path (face J) hinv route12r53309 (by decide +kernel)

/-- Row (2,12), `t = 53453 + 59049z`: buyer `126112132882 + 139314069504z`. -/
def route12r53453 : Chain :=
  ⟨⟨126112132882, 139314069504⟩, 18,
    [⟨⟨34991637202, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨104974911604, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r53453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126112132882 139314069504 :=
  path (face J) hinv route12r53453 (by decide +kernel)

/-- Row (2,12), `t = 53874 + 59049z`: buyer `127105396498 + 139314069504z`. -/
def route12r53874 : Chain :=
  ⟨⟨127105396498, 139314069504⟩, 18,
    [⟨⟨107245178290, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨70534465138, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨89270182450, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r53874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127105396498 139314069504 :=
  path (face J) hinv route12r53874 (by decide +kernel)

/-- Row (2,12), `t = 53875 + 59049z`: buyer `127107755794 + 139314069504z`. -/
def route12r53875 : Chain :=
  ⟨⟨127107755794, 139314069504⟩, 18,
    [⟨⟨107247168946, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨33476939794, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨19838186443, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨70535774386, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r53875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127107755794 139314069504 :=
  path (face J) hinv route12r53875 (by decide +kernel)

/-- Row (2,12), `t = 54142 + 59049z`: buyer `127737687826 + 139314069504z`. -/
def route12r54142 : Chain :=
  ⟨⟨127737687826, 139314069504⟩, 18,
    [⟨⟨33642847819, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨89714260882, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨70885341874, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨79746009652, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r54142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127737687826 139314069504 :=
  path (face J) hinv route12r54142 (by decide +kernel)

/-- Row (2,12), `t = 54239 + 59049z`: buyer `127966539538 + 139314069504z`. -/
def route12r54239 : Chain :=
  ⟨⟨127966539538, 139314069504⟩, 18,
    [⟨⟨12638670571, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨119833321204, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨71012338354, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127966539538 139314069504 :=
  path (face J) hinv route12r54239 (by decide +kernel)

/-- Row (2,12), `t = 54259 + 59049z`: buyer `128013725458 + 139314069504z`. -/
def route12r54259 : Chain :=
  ⟨⟨128013725458, 139314069504⟩, 18,
    [⟨⟨4214443636, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨71038523188, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128013725458 139314069504 :=
  path (face J) hinv route12r54259 (by decide +kernel)

/-- Row (2,12), `t = 54283 + 59049z`: buyer `128070348562 + 139314069504z`. -/
def route12r54283 : Chain :=
  ⟨⟨128070348562, 139314069504⟩, 18,
    [⟨⟨33730462171, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨71069944987, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r54283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128070348562 139314069504 :=
  path (face J) hinv route12r54283 (by decide +kernel)

/-- Row (2,12), `t = 54441 + 59049z`: buyer `128443117330 + 139314069504z`. -/
def route12r54441 : Chain :=
  ⟨⟨128443117330, 139314069504⟩, 18,
    [⟨⟨45104853268, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15034951090, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨21407186251, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨40093202962, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨71276805172, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128443117330 139314069504 :=
  path (face J) hinv route12r54441 (by decide +kernel)

/-- Row (2,12), `t = 54496 + 59049z`: buyer `128572878610 + 139314069504z`. -/
def route12r54496 : Chain :=
  ⟨⟨128572878610, 139314069504⟩, 18,
    [⟨⟨108483366322, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨40133707570, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨53511610132, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨35674406731, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r54496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128572878610 139314069504 :=
  path (face J) hinv route12r54496 (by decide +kernel)

/-- Row (2,12), `t = 54506 + 59049z`: buyer `128596471570 + 139314069504z`. -/
def route12r54506 : Chain :=
  ⟨⟨128596471570, 139314069504⟩, 18,
    [⟨⟨17840476468, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨111628882, 120932352⟩, true, 11, 11⟩,
     ⟨⟨80282144116, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r54506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128596471570 139314069504 :=
  path (face J) hinv route12r54506 (by decide +kernel)

/-- Row (2,12), `t = 54512 + 59049z`: buyer `128610627346 + 139314069504z`. -/
def route12r54512 : Chain :=
  ⟨⟨128610627346, 139314069504⟩, 18,
    [⟨⟨25404568363, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8921220139, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨45163677106, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨71369761330, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128610627346 139314069504 :=
  path (face J) hinv route12r54512 (by decide +kernel)

/-- Row (2,12), `t = 54532 + 59049z`: buyer `128657813266 + 139314069504z`. -/
def route12r54532 : Chain :=
  ⟨⟨128657813266, 139314069504⟩, 18,
    [⟨⟨108555029938, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨16942592692, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨71395946164, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128657813266 139314069504 :=
  path (face J) hinv route12r54532 (by decide +kernel)

/-- Row (2,12), `t = 54556 + 59049z`: buyer `128714436370 + 139314069504z`. -/
def route12r54556 : Chain :=
  ⟨⟨128714436370, 139314069504⟩, 18,
    [⟨⟨76275221554, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨71427367963, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r54556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128714436370 139314069504 :=
  path (face J) hinv route12r54556 (by decide +kernel)

/-- Row (2,12), `t = 54714 + 59049z`: buyer `129087205138 + 139314069504z`. -/
def route12r54714 : Chain :=
  ⟨⟨129087205138, 139314069504⟩, 18,
    [⟨⟨114744182347, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨40294253332, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨71634228148, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129087205138 139314069504 :=
  path (face J) hinv route12r54714 (by decide +kernel)

/-- Row (2,12), `t = 54767 + 59049z`: buyer `129212247826 + 139314069504z`. -/
def route12r54767 : Chain :=
  ⟨⟨129212247826, 139314069504⟩, 18,
    [⟨⟨35851808971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26888856715, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨15124981906, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨90749891476, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r54767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129212247826 139314069504 :=
  path (face J) hinv route12r54767 (by decide +kernel)

/-- Row (2,12), `t = 54769 + 59049z`: buyer `129216966418 + 139314069504z`. -/
def route12r54769 : Chain :=
  ⟨⟨129216966418, 139314069504⟩, 18,
    [⟨⟨109026815410, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨38286508564, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨35853118219, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30251068498, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r54769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129216966418 139314069504 :=
  path (face J) hinv route12r54769 (by decide +kernel)

/-- Row (2,12), `t = 54805 + 59049z`: buyer `129301901074 + 139314069504z`. -/
def route12r54805 : Chain :=
  ⟨⟨129301901074, 139314069504⟩, 18,
    [⟨⟨109098479026, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨71753369131, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2837901835, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨71753369140, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129301901074 139314069504 :=
  path (face J) hinv route12r54805 (by decide +kernel)

/-- Row (2,12), `t = 54829 + 59049z`: buyer `129358524178 + 139314069504z`. -/
def route12r54829 : Chain :=
  ⟨⟨129358524178, 139314069504⟩, 18,
    [⟨⟨71784790930, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨71784790939, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129358524178 139314069504 :=
  path (face J) hinv route12r54829 (by decide +kernel)

/-- Row (2,12), `t = 54860 + 59049z`: buyer `129431662354 + 139314069504z`. -/
def route12r54860 : Chain :=
  ⟨⟨129431662354, 139314069504⟩, 18,
    [⟨⟨109207965106, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨27301991275, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨121205324404, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨599220658, 644972544⟩, true, 15, 15⟩,
     ⟨⟨35912688715, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r54860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129431662354 139314069504 :=
  path (face J) hinv route12r54860 (by decide +kernel)

/-- Row (2,12), `t = 54876 + 59049z`: buyer `129469411090 + 139314069504z`. -/
def route12r54876 : Chain :=
  ⟨⟨129469411090, 139314069504⟩, 18,
    [⟨⟨15155084242, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨71846325298, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r54876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129469411090 139314069504 :=
  path (face J) hinv route12r54876 (by decide +kernel)

/-- Row (2,12), `t = 54919 + 59049z`: buyer `129570860818 + 139314069504z`. -/
def route12r54919 : Chain :=
  ⟨⟨129570860818, 139314069504⟩, 18,
    [⟨⟨109325413810, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨71902622683, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨121335675787, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r54919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129570860818 139314069504 :=
  path (face J) hinv route12r54919 (by decide +kernel)

/-- Row (2,12), `t = 55079 + 59049z`: buyer `129948348178 + 139314069504z`. -/
def route12r55079 : Chain :=
  ⟨⟨129948348178, 139314069504⟩, 18,
    [⟨⟨25668809515, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨72112101355, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r55079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129948348178 139314069504 :=
  path (face J) hinv route12r55079 (by decide +kernel)

/-- Row (2,12), `t = 55102 + 59049z`: buyer `130002611986 + 139314069504z`. -/
def route12r55102 : Chain :=
  ⟨⟨130002611986, 139314069504⟩, 18,
    [⟨⟨72142213915, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r55102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130002611986 139314069504 :=
  path (face J) hinv route12r55102 (by decide +kernel)

/-- Row (2,12), `t = 55234 + 59049z`: buyer `130314039058 + 139314069504z`. -/
def route12r55234 : Chain :=
  ⟨⟨130314039058, 139314069504⟩, 18,
    [⟨⟨109952470450, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨18078758452, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨317790676, 339738624⟩, false, 22, 22⟩,
     ⟨⟨357514507, 382205952⟩, false, 19, 19⟩,
     ⟨⟨30507904891, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r55234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130314039058 139314069504 :=
  path (face J) hinv route12r55234 (by decide +kernel)

/-- Row (2,12), `t = 55442 + 59049z`: buyer `130804772626 + 139314069504z`. -/
def route12r55442 : Chain :=
  ⟨⟨130804772626, 139314069504⟩, 18,
    [⟨⟨40830387796, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨68901279508, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨72587356084, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r55442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130804772626 139314069504 :=
  path (face J) hinv route12r55442 (by decide +kernel)

/-- Row (2,12), `t = 55443 + 59049z`: buyer `130807131922 + 139314069504z`. -/
def route12r55443 : Chain :=
  ⟨⟨130807131922, 139314069504⟩, 18,
    [⟨⟨116273006155, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨72588665323, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r55443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130807131922 139314069504 :=
  path (face J) hinv route12r55443 (by decide +kernel)

/-- Row (2,12), `t = 55998 + 59049z`: buyer `132116541202 + 139314069504z`. -/
def route12r55998 : Chain :=
  ⟨⟨132116541202, 139314069504⟩, 18,
    [⟨⟨111473331634, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨30929889844, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨36657647227, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨46394834770, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r55998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132116541202 139314069504 :=
  path (face J) hinv route12r55998 (by decide +kernel)

/-- Row (2,12), `t = 56170 + 59049z`: buyer `132522340114 + 139314069504z`. -/
def route12r56170 : Chain :=
  ⟨⟨132522340114, 139314069504⟩, 18,
    [⟨⟨111815724466, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨73540484011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨117797636107, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨69806006578, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨41366522260, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r56170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132522340114 139314069504 :=
  path (face J) hinv route12r56170 (by decide +kernel)

/-- Row (2,12), `t = 56444 + 59049z`: buyer `133168787218 + 139314069504z`. -/
def route12r56444 : Chain :=
  ⟨⟨133168787218, 139314069504⟩, 18,
    [⟨⟨70146521659, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨73899216235, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r56444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133168787218 139314069504 :=
  path (face J) hinv route12r56444 (by decide +kernel)

/-- Row (2,12), `t = 56455 + 59049z`: buyer `133194739474 + 139314069504z`. -/
def route12r56455 : Chain :=
  ⟨⟨133194739474, 139314069504⟩, 18,
    [⟨⟨9239202235, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨124729230196, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r56455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133194739474 139314069504 :=
  path (face J) hinv route12r56455 (by decide +kernel)

/-- Row (2,12), `t = 56728 + 59049z`: buyer `133838827282 + 139314069504z`. -/
def route12r56728 : Chain :=
  ⟨⟨133838827282, 139314069504⟩, 18,
    [⟨⟨111406561291, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨74271040660, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨37135520434, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r56728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133838827282 139314069504 :=
  path (face J) hinv route12r56728 (by decide +kernel)

/-- Row (2,12), `t = 56761 + 59049z`: buyer `133916684050 + 139314069504z`. -/
def route12r56761 : Chain :=
  ⟨⟨133916684050, 139314069504⟩, 18,
    [⟨⟨39679017490, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨10450440820, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨74314245844, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r56761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133916684050 139314069504 :=
  path (face J) hinv route12r56761 (by decide +kernel)

/-- Row (2,12), `t = 56768 + 59049z`: buyer `133933199122 + 139314069504z`. -/
def route12r56768 : Chain :=
  ⟨⟨133933199122, 139314069504⟩, 18,
    [⟨⟨7838797204, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨37161705268, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r56768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133933199122 139314069504 :=
  path (face J) hinv route12r56768 (by decide +kernel)

/-- Row (2,12), `t = 56922 + 59049z`: buyer `134296530706 + 139314069504z`. -/
def route12r56922 : Chain :=
  ⟨⟨134296530706, 139314069504⟩, 18,
    [⟨⟨74525033755, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨29843673490, 30958682112⟩, false, 19, 19⟩], 18⟩

theorem row12r56922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134296530706 139314069504 :=
  path (face J) hinv route12r56922 (by decide +kernel)

/-- Row (2,12), `t = 56950 + 59049z`: buyer `134362590994 + 139314069504z`. -/
def route12r56950 : Chain :=
  ⟨⟨134362590994, 139314069504⟩, 18,
    [⟨⟨7863928507, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨20970476020, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨37280846260, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r56950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134362590994 139314069504 :=
  path (face J) hinv route12r56950 (by decide +kernel)

/-- Row (2,12), `t = 57223 + 59049z`: buyer `135006678802 + 139314069504z`. -/
def route12r57223 : Chain :=
  ⟨⟨135006678802, 139314069504⟩, 18,
    [⟨⟨35557314580, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨37459557298, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨112378673620, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨37459557748, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r57223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135006678802 139314069504 :=
  path (face J) hinv route12r57223 (by decide +kernel)

/-- Row (2,12), `t = 57274 + 59049z`: buyer `135127002898 + 139314069504z`. -/
def route12r57274 : Chain :=
  ⟨⟨135127002898, 139314069504⟩, 18,
    [⟨⟨15817335499, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨17794502443, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨37492943410, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r57274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135127002898 139314069504 :=
  path (face J) hinv route12r57274 (by decide +kernel)

/-- Row (2,12), `t = 57307 + 59049z`: buyer `135204859666 + 139314069504z`. -/
def route12r57307 : Chain :=
  ⟨⟨135204859666, 139314069504⟩, 18,
    [⟨⟨53414265547, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨18757272916, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨36635284, 37748736⟩, false, 22, 22⟩,
     ⟨⟨75029091796, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r57307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135204859666 139314069504 :=
  path (face J) hinv route12r57307 (by decide +kernel)

/-- Row (2,12), `t = 57314 + 59049z`: buyer `135221374738 + 139314069504z`. -/
def route12r57314 : Chain :=
  ⟨⟨135221374738, 139314069504⟩, 18,
    [⟨⟨71227720027, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨4689891019, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨37519128244, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r57314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135221374738 139314069504 :=
  path (face J) hinv route12r57314 (by decide +kernel)

/-- Row (2,12), `t = 57398 + 59049z`: buyer `135419555602 + 139314069504z`. -/
def route12r57398 : Chain :=
  ⟨⟨135419555602, 139314069504⟩, 18,
    [⟨⟨13374770923, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8916513931, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨75148232788, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r57398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135419555602 139314069504 :=
  path (face J) hinv route12r57398 (by decide +kernel)

/-- Row (2,12), `t = 57547 + 59049z`: buyer `135771090706 + 139314069504z`. -/
def route12r57547 : Chain :=
  ⟨⟨135771090706, 139314069504⟩, 18,
    [⟨⟨127141835275, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨127141834132, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨18835827220, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨37671654898, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r57547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135771090706 139314069504 :=
  path (face J) hinv route12r57547 (by decide +kernel)

/-- Row (2,12), `t = 57580 + 59049z`: buyer `135848947474 + 139314069504z`. -/
def route12r57580 : Chain :=
  ⟨⟨135848947474, 139314069504⟩, 18,
    [⟨⟨80503079986, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨18846628660, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨75386514772, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r57580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135848947474 139314069504 :=
  path (face J) hinv route12r57580 (by decide +kernel)

/-- Row (2,12), `t = 57817 + 59049z`: buyer `136408100626 + 139314069504z`. -/
def route12r57817 : Chain :=
  ⟨⟨136408100626, 139314069504⟩, 18,
    [⟨⟨95803768891, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨37848402523, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r57817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136408100626 139314069504 :=
  path (face J) hinv route12r57817 (by decide +kernel)

/-- Row (2,12), `t = 57877 + 59049z`: buyer `136549658386 + 139314069504z`. -/
def route12r57877 : Chain :=
  ⟨⟨136549658386, 139314069504⟩, 18,
    [⟨⟨17981848018, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨75775359547, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r57877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136549658386 139314069504 :=
  path (face J) hinv route12r57877 (by decide +kernel)

/-- Row (2,12), `t = 57911 + 59049z`: buyer `136629874450 + 139314069504z`. -/
def route12r57911 : Chain :=
  ⟨⟨136629874450, 139314069504⟩, 18,
    [⟨⟨9477484219, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨37909936882, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r57911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136629874450 139314069504 :=
  path (face J) hinv route12r57911 (by decide +kernel)

/-- Row (2,12), `t = 57968 + 59049z`: buyer `136764354322 + 139314069504z`. -/
def route12r57968 : Chain :=
  ⟨⟨136764354322, 139314069504⟩, 18,
    [⟨⟨75894500530, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18973625131, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨39573019, 40310784⟩, false, 11, 11⟩,
     ⟨⟨75894500539, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r57968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136764354322 139314069504 :=
  path (face J) hinv route12r57968 (by decide +kernel)

/-- Row (2,12), `t = 58150 + 59049z`: buyer `137193746194 + 139314069504z`. -/
def route12r58150 : Chain :=
  ⟨⟨137193746194, 139314069504⟩, 18,
    [⟨⟨42824690164, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨85649380372, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨96355552690, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨76132782523, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r58150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137193746194 139314069504 :=
  path (face J) hinv route12r58150 (by decide +kernel)

/-- Row (2,12), `t = 58181 + 59049z`: buyer `137266884370 + 139314069504z`. -/
def route12r58181 : Chain :=
  ⟨⟨137266884370, 139314069504⟩, 18,
    [⟨⟨115818933682, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨12050865019, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨38086684507, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r58181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137266884370 139314069504 :=
  path (face J) hinv route12r58181 (by decide +kernel)

/-- Row (2,12), `t = 58241 + 59049z`: buyer `137408442130 + 139314069504z`. -/
def route12r58241 : Chain :=
  ⟨⟨137408442130, 139314069504⟩, 18,
    [⟨⟨19062980875, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16084390132, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨6031646299, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨76251923515, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r58241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137408442130 139314069504 :=
  path (face J) hinv route12r58241 (by decide +kernel)

/-- Row (2,12), `t = 58332 + 59049z`: buyer `137623138066 + 139314069504z`. -/
def route12r58332 : Chain :=
  ⟨⟨137623138066, 139314069504⟩, 18,
    [⟨⟨76371064498, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2684920276, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨447486706, 452984832⟩, false, 24, 24⟩,
     ⟨⟨76371064507, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r58332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137623138066 139314069504 :=
  path (face J) hinv route12r58332 (by decide +kernel)

/-- Row (2,12), `t = 58408 + 59049z`: buyer `137802444562 + 139314069504z`. -/
def route12r58408 : Chain :=
  ⟨⟨137802444562, 139314069504⟩, 18,
    [⟨⟨96783061195, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨38235283435, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r58408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137802444562 139314069504 :=
  path (face J) hinv route12r58408 (by decide +kernel)

/-- Row (2,12), `t = 58423 + 59049z`: buyer `137837834002 + 139314069504z`. -/
def route12r58423 : Chain :=
  ⟨⟨137837834002, 139314069504⟩, 18,
    [⟨⟨129077221771, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨76490205490, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨76490205499, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r58423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137837834002 139314069504 :=
  path (face J) hinv route12r58423 (by decide +kernel)

/-- Row (2,12), `t = 58454 + 59049z`: buyer `137910972178 + 139314069504z`. -/
def route12r58454 : Chain :=
  ⟨⟨137910972178, 139314069504⟩, 18,
    [⟨⟨38265395995, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r58454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137910972178 139314069504 :=
  path (face J) hinv route12r58454 (by decide +kernel)

/-- Row (2,12), `t = 58469 + 59049z`: buyer `137946361618 + 139314069504z`. -/
def route12r58469 : Chain :=
  ⟨⟨137946361618, 139314069504⟩, 18,
    [⟨⟨116392242610, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨9568803826, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨57412822987, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨32294712916, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r58469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137946361618 139314069504 :=
  path (face J) hinv route12r58469 (by decide +kernel)

/-- Row (2,12), `t = 58727 + 59049z`: buyer `138555059986 + 139314069504z`. -/
def route12r58727 : Chain :=
  ⟨⟨138555059986, 139314069504⟩, 18,
    [⟨⟨38444107474, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨64874431378, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r58727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138555059986 139314069504 :=
  path (face J) hinv route12r58727 (by decide +kernel)

/-- Row (2,12), `t = 58914 + 59049z`: buyer `138996248338 + 139314069504z`. -/
def route12r58914 : Chain :=
  ⟨⟨138996248338, 139314069504⟩, 18,
    [⟨⟨86774673547, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨86774673556, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9641630395, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨48810753874, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r58914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138996248338 139314069504 :=
  path (face J) hinv route12r58914 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row12
