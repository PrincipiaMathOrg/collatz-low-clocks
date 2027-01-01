import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,15): 88 new classes

Formalizes the 88 new exact face-price Bottom-helper paths of
n-a955d71cb6 on row (2,15) (t list in note.md, mod 6561), each
at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 88 whole ternary progressions only (each 1/6561
of the row parameter, not lifts of the 404 mod-2187 classes,
whose 1212 lifts are excluded; parent t=1425 mod 2187 has all
three lifts paid by separate certificates, no mod-2187 certificate): no whole row is closed,
neither callback is discharged, and Collatz itself remains open.
Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Binary overlap not computed, no net coverage
claimed. -/

namespace CollatzConjecture.UnifiedTernary6561Row15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,15), `t = 15 + 6561z`: buyer `289697554 + 123834728448z`. -/
def route15r15 : Chain :=
  ⟨⟨289697554, 123834728448⟩, 21,
    [⟨⟨22915531, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨36212203, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨144848818, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨33910642, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨180856756, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r15_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289697554 123834728448 :=
  path (face J) hinv route15r15 (by decide +kernel)

/-- Row (2,15), `t = 33 + 6561z`: buyer `629436178 + 123834728448z`. -/
def route15r33 : Chain :=
  ⟨⟨629436178, 123834728448⟩, 21,
    [⟨⟨49789387, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨78679531, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨314718130, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨147357460, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨196477003, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨392953906, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r33_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 629436178 123834728448 :=
  path (face J) hinv route15r33 (by decide +kernel)

/-- Row (2,15), `t = 48 + 6561z`: buyer `912551698 + 123834728448z`. -/
def route15r48 : Chain :=
  ⟨⟨912551698, 123834728448⟩, 21,
    [⟨⟨569701531, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r48_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 912551698 123834728448 :=
  path (face J) hinv route15r48 (by decide +kernel)

/-- Row (2,15), `t = 96 + 6561z`: buyer `1818521362 + 123834728448z`. -/
def route15r96 : Chain :=
  ⟨⟨1818521362, 123834728448⟩, 21,
    [⟨⟨1135293931, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r96_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1818521362 123834728448 :=
  path (face J) hinv route15r96 (by decide +kernel)

/-- Row (2,15), `t = 198 + 6561z`: buyer `3743706898 + 123834728448z`. -/
def route15r198 : Chain :=
  ⟨⟨3743706898, 123834728448⟩, 21,
    [⟨⟨296133067, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨467963371, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1871853490, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨1168588891, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3743706898 123834728448 :=
  path (face J) hinv route15r198 (by decide +kernel)

/-- Row (2,15), `t = 293 + 6561z`: buyer `5536771858 + 123834728448z`. -/
def route15r293 : Chain :=
  ⟨⟨5536771858, 123834728448⟩, 21,
    [⟨⟨4671651250, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨3456579403, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3456579412, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5536771858 123834728448 :=
  path (face J) hinv route15r293 (by decide +kernel)

/-- Row (2,15), `t = 350 + 6561z`: buyer `6612610834 + 123834728448z`. -/
def route15r350 : Chain :=
  ⟨⟨6612610834, 123834728448⟩, 21,
    [⟨⟨1741592971, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2064110194, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6612610834 123834728448 :=
  path (face J) hinv route15r350 (by decide +kernel)

/-- Row (2,15), `t = 417 + 6561z`: buyer `7877193490 + 123834728448z`. -/
def route15r417 : Chain :=
  ⟨⟨7877193490, 123834728448⟩, 21,
    [⟨⟨623098315, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨3500974891, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨3323191060, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨4917693115, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7877193490 123834728448 :=
  path (face J) hinv route15r417 (by decide +kernel)

/-- Row (2,15), `t = 465 + 6561z`: buyer `8783163154 + 123834728448z`. -/
def route15r465 : Chain :=
  ⟨⟨8783163154, 123834728448⟩, 21,
    [⟨⟨694761931, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨8224928299, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨5483285515, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8783163154 123834728448 :=
  path (face J) hinv route15r465 (by decide +kernel)

/-- Row (2,15), `t = 471 + 6561z`: buyer `8896409362 + 123834728448z`. -/
def route15r471 : Chain :=
  ⟨⟨8896409362, 123834728448⟩, 21,
    [⟨⟨703719883, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨3953959723, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨3753172756, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨2776992283, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8896409362 123834728448 :=
  path (face J) hinv route15r471 (by decide +kernel)

/-- Row (2,15), `t = 662 + 6561z`: buyer `12501413650 + 123834728448z`. -/
def route15r662 : Chain :=
  ⟨⟨12501413650, 123834728448⟩, 21,
    [⟨⟨988881355, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨548758900, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨7804570996, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12501413650 123834728448 :=
  path (face J) hinv route15r662 (by decide +kernel)

/-- Row (2,15), `t = 680 + 6561z`: buyer `12841152274 + 123834728448z`. -/
def route15r680 : Chain :=
  ⟨⟨12841152274, 123834728448⟩, 21,
    [⟨⟨9018751636, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨2004167026, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8016668146, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12841152274 123834728448 :=
  path (face J) hinv route15r680 (by decide +kernel)

/-- Row (2,15), `t = 695 + 6561z`: buyer `13124267794 + 123834728448z`. -/
def route15r695 : Chain :=
  ⟨⟨13124267794, 123834728448⟩, 21,
    [⟨⟨8193415771, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13124267794 123834728448 :=
  path (face J) hinv route15r695 (by decide +kernel)

/-- Row (2,15), `t = 771 + 6561z`: buyer `14558719762 + 123834728448z`. -/
def route15r771 : Chain :=
  ⟨⟨14558719762, 123834728448⟩, 21,
    [⟨⟨2272234267, 19327352832⟩, true, 31, 31⟩], 21⟩

theorem row15r771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14558719762 123834728448 :=
  path (face J) hinv route15r771 (by decide +kernel)

/-- Row (2,15), `t = 821 + 6561z`: buyer `15502438162 + 123834728448z`. -/
def route15r821 : Chain :=
  ⟨⟨15502438162, 123834728448⟩, 21,
    [⟨⟨1531105003, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨71770546, 573308928⟩, true, 18, 18⟩,
     ⟨⟨2419523956, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15502438162 123834728448 :=
  path (face J) hinv route15r821 (by decide +kernel)

/-- Row (2,15), `t = 834 + 6561z`: buyer `15747804946 + 123834728448z`. -/
def route15r834 : Chain :=
  ⟨⟨15747804946, 123834728448⟩, 21,
    [⟨⟨4147570027, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2457819316, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9831277099, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15747804946 123834728448 :=
  path (face J) hinv route15r834 (by decide +kernel)

/-- Row (2,15), `t = 870 + 6561z`: buyer `16427282194 + 123834728448z`. -/
def route15r870 : Chain :=
  ⟨⟨16427282194, 123834728448⟩, 21,
    [⟨⟨1299423691, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨2884351339, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨11537405362, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1081631755, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨15383207188, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨5127735700, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16427282194 123834728448 :=
  path (face J) hinv route15r870 (by decide +kernel)

/-- Row (2,15), `t = 1049 + 6561z`: buyer `19805794066 + 123834728448z`. -/
def route15r1049 : Chain :=
  ⟨⟨19805794066, 123834728448⟩, 21,
    [⟨⟨1566669259, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨7824511252, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2608170418, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨12364659730, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19805794066 123834728448 :=
  path (face J) hinv route15r1049 (by decide +kernel)

/-- Row (2,15), `t = 1118 + 6561z`: buyer `21108125458 + 123834728448z`. -/
def route15r1118 : Chain :=
  ⟨⟨21108125458, 123834728448⟩, 21,
    [⟨⟨1669685707, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨2638515691, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨10554062770, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨6588849403, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21108125458 123834728448 :=
  path (face J) hinv route15r1118 (by decide +kernel)

/-- Row (2,15), `t = 1140 + 6561z`: buyer `21523361554 + 123834728448z`. -/
def route15r1140 : Chain :=
  ⟨⟨21523361554, 123834728448⟩, 21,
    [⟨⟨7558272370, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1679616082, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r1140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21523361554 123834728448 :=
  path (face J) hinv route15r1140 (by decide +kernel)

/-- Row (2,15), `t = 1203 + 6561z`: buyer `22712446738 + 123834728448z`. -/
def route15r1203 : Chain :=
  ⟨⟨22712446738, 123834728448⟩, 21,
    [⟨⟨21268903060, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨110775538, 603979776⟩, false, 26, 26⟩,
     ⟨⟨14179268683, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22712446738 123834728448 :=
  path (face J) hinv route15r1203 (by decide +kernel)

/-- Row (2,15), `t = 1251 + 6561z`: buyer `23618416402 + 123834728448z`. -/
def route15r1251 : Chain :=
  ⟨⟨23618416402, 123834728448⟩, 21,
    [⟨⟨14744861083, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r1251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23618416402 123834728448 :=
  path (face J) hinv route15r1251 (by decide +kernel)

/-- Row (2,15), `t = 1309 + 6561z`: buyer `24713129746 + 123834728448z`. -/
def route15r1309 : Chain :=
  ⟨⟨24713129746, 123834728448⟩, 21,
    [⟨⟨21967226443, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨203400235, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨50850100, 254803968⟩, true, 20, 20⟩,
     ⟨⟨15428285236, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24713129746 123834728448 :=
  path (face J) hinv route15r1309 (by decide +kernel)

/-- Row (2,15), `t = 1400 + 6561z`: buyer `26430697234 + 123834728448z`. -/
def route15r1400 : Chain :=
  ⟨⟨26430697234, 123834728448⟩, 21,
    [⟨⟨9281561716, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16500554164, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26430697234 123834728448 :=
  path (face J) hinv route15r1400 (by decide +kernel)

/-- Row (2,15), `t = 1425 + 6561z`: buyer `26902556434 + 123834728448z`. -/
def route15r1425 : Chain :=
  ⟨⟨26902556434, 123834728448⟩, 21,
    [⟨⟨2128034251, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨3362819563, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨13451278258, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨16795133362, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25192700308, 115964116992⟩, false, 32, 32⟩], 21⟩

theorem row15r1425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26902556434 123834728448 :=
  path (face J) hinv route15r1425 (by decide +kernel)

/-- Row (2,15), `t = 1582 + 6561z`: buyer `29865832210 + 123834728448z`. -/
def route15r1582 : Chain :=
  ⟨⟨29865832210, 123834728448⟩, 21,
    [⟨⟨2362433995, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨3318425803, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨983237275, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨18645092020, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29865832210 123834728448 :=
  path (face J) hinv route15r1582 (by decide +kernel)

/-- Row (2,15), `t = 1587 + 6561z`: buyer `29960204050 + 123834728448z`. -/
def route15r1587 : Chain :=
  ⟨⟨29960204050, 123834728448⟩, 21,
    [⟨⟨21042008875, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨4676001940, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18704007892, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29960204050 123834728448 :=
  path (face J) hinv route15r1587 (by decide +kernel)

/-- Row (2,15), `t = 1608 + 6561z`: buyer `30356565778 + 123834728448z`. -/
def route15r1608 : Chain :=
  ⟨⟨30356565778, 123834728448⟩, 21,
    [⟨⟨5330096596, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨281079316, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨9475727284, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30356565778 123834728448 :=
  path (face J) hinv route15r1608 (by decide +kernel)

/-- Row (2,15), `t = 1644 + 6561z`: buyer `31036043026 + 123834728448z`. -/
def route15r1644 : Chain :=
  ⟨⟨31036043026, 123834728448⟩, 21,
    [⟨⟨16348203730, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨13093330708, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨9687824443, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3065288203, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨9687824434, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31036043026 123834728448 :=
  path (face J) hinv route15r1644 (by decide +kernel)

/-- Row (2,15), `t = 1770 + 6561z`: buyer `33414213394 + 123834728448z`. -/
def route15r1770 : Chain :=
  ⟨⟨33414213394, 123834728448⟩, 21,
    [⟨⟨10430164459, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r1770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33414213394 123834728448 :=
  path (face J) hinv route15r1770 (by decide +kernel)

/-- Row (2,15), `t = 1898 + 6561z`: buyer `35830132498 + 123834728448z`. -/
def route15r1898 : Chain :=
  ⟨⟨35830132498, 123834728448⟩, 21,
    [⟨⟨22368575323, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r1898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35830132498 123834728448 :=
  path (face J) hinv route15r1898 (by decide +kernel)

/-- Row (2,15), `t = 1942 + 6561z`: buyer `36660604690 + 123834728448z`. -/
def route15r1942 : Chain :=
  ⟨⟨36660604690, 123834728448⟩, 21,
    [⟨⟨30932385202, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨8582638132, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨11443517515, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12873957202, 43486543872⟩, false, 29, 29⟩], 21⟩

theorem row15r1942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36660604690 123834728448 :=
  path (face J) hinv route15r1942 (by decide +kernel)

/-- Row (2,15), `t = 1974 + 6561z`: buyer `37264584466 + 123834728448z`. -/
def route15r1974 : Chain :=
  ⟨⟨37264584466, 123834728448⟩, 21,
    [⟨⟨1226817595, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨23264096626, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37264584466 123834728448 :=
  path (face J) hinv route15r1974 (by decide +kernel)

/-- Row (2,15), `t = 1989 + 6561z`: buyer `37547699986 + 123834728448z`. -/
def route15r1989 : Chain :=
  ⟨⟨37547699986, 123834728448⟩, 21,
    [⟨⟨14833659250, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨11125244404, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨22250488852, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨23440844251, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r1989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37547699986 123834728448 :=
  path (face J) hinv route15r1989 (by decide +kernel)

/-- Row (2,15), `t = 2043 + 6561z`: buyer `38566915858 + 123834728448z`. -/
def route15r2043 : Chain :=
  ⟨⟨38566915858, 123834728448⟩, 21,
    [⟨⟨7618156219, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨12038567851, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r2043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38566915858 123834728448 :=
  path (face J) hinv route15r2043 (by decide +kernel)

/-- Row (2,15), `t = 2115 + 6561z`: buyer `39925870354 + 123834728448z`. -/
def route15r2115 : Chain :=
  ⟨⟨39925870354, 123834728448⟩, 21,
    [⟨⟨7010303707, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1314431947, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨6231381076, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r2115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39925870354 123834728448 :=
  path (face J) hinv route15r2115 (by decide +kernel)

/-- Row (2,15), `t = 2139 + 6561z`: buyer `40378855186 + 123834728448z`. -/
def route15r2139 : Chain :=
  ⟨⟨40378855186, 123834728448⟩, 21,
    [⟨⟨12604160251, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r2139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40378855186 123834728448 :=
  path (face J) hinv route15r2139 (by decide +kernel)

/-- Row (2,15), `t = 2234 + 6561z`: buyer `42171920146 + 123834728448z`. -/
def route15r2234 : Chain :=
  ⟨⟨42171920146, 123834728448⟩, 21,
    [⟨⟨3335864779, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨3123845938, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨26327722132, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42171920146 123834728448 :=
  path (face J) hinv route15r2234 (by decide +kernel)

/-- Row (2,15), `t = 2343 + 6561z`: buyer `44229226258 + 123834728448z`. -/
def route15r2343 : Chain :=
  ⟨⟨44229226258, 123834728448⟩, 21,
    [⟨⟨10354533076, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨273019915, 764411904⟩, false, 20, 20⟩,
     ⟨⟨27612088210, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44229226258 123834728448 :=
  path (face J) hinv route15r2343 (by decide +kernel)

/-- Row (2,15), `t = 2412 + 6561z`: buyer `45531557650 + 123834728448z`. -/
def route15r2412 : Chain :=
  ⟨⟨45531557650, 123834728448⟩, 21,
    [⟨⟨3601617355, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨5691444715, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨22765778866, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨14212563643, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r2412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45531557650 123834728448 :=
  path (face J) hinv route15r2412 (by decide +kernel)

/-- Row (2,15), `t = 2603 + 6561z`: buyer `49136561938 + 123834728448z`. -/
def route15r2603 : Chain :=
  ⟨⟨49136561938, 123834728448⟩, 21,
    [⟨⟨4852993771, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨19411975090, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨30675713716, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49136561938 123834728448 :=
  path (face J) hinv route15r2603 (by decide +kernel)

/-- Row (2,15), `t = 2621 + 6561z`: buyer `49476300562 + 123834728448z`. -/
def route15r2621 : Chain :=
  ⟨⟨49476300562, 123834728448⟩, 21,
    [⟨⟨3913652683, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨6184537579, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨24738150322, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨1221637051, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨30887810866, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49476300562 123834728448 :=
  path (face J) hinv route15r2621 (by decide +kernel)

/-- Row (2,15), `t = 2866 + 6561z`: buyer `54100520722 + 123834728448z`. -/
def route15r2866 : Chain :=
  ⟨⟨54100520722, 123834728448⟩, 21,
    [⟨⟨33774688747, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r2866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54100520722 123834728448 :=
  path (face J) hinv route15r2866 (by decide +kernel)

/-- Row (2,15), `t = 2902 + 6561z`: buyer `54779997970 + 123834728448z`. -/
def route15r2902 : Chain :=
  ⟨⟨54779997970, 123834728448⟩, 21,
    [⟨⟨48693331531, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3206145259, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨11888020, 26873856⟩, true, 12, 12⟩,
     ⟨⟨17099441524, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r2902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54779997970 123834728448 :=
  path (face J) hinv route15r2902 (by decide +kernel)

/-- Row (2,15), `t = 3005 + 6561z`: buyer `56724057874 + 123834728448z`. -/
def route15r3005 : Chain :=
  ⟨⟨56724057874, 123834728448⟩, 21,
    [⟨⟨29879339122, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨35412550075, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r3005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56724057874 123834728448 :=
  path (face J) hinv route15r3005 (by decide +kernel)

/-- Row (2,15), `t = 3059 + 6561z`: buyer `57743273746 + 123834728448z`. -/
def route15r3059 : Chain :=
  ⟨⟨57743273746, 123834728448⟩, 21,
    [⟨⟨4567583179, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨7217909227, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨28871636914, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨18024420763, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r3059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57743273746 123834728448 :=
  path (face J) hinv route15r3059 (by decide +kernel)

/-- Row (2,15), `t = 3192 + 6561z`: buyer `60253564690 + 123834728448z`. -/
def route15r3192 : Chain :=
  ⟨⟨60253564690, 123834728448⟩, 21,
    [⟨⟨4766151115, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨7531695595, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨30126782386, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨37616003803, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r3192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60253564690 123834728448 :=
  path (face J) hinv route15r3192 (by decide +kernel)

/-- Row (2,15), `t = 3273 + 6561z`: buyer `61782388498 + 123834728448z`. -/
def route15r3273 : Chain :=
  ⟨⟨61782388498, 123834728448⟩, 21,
    [⟨⟨38570440978, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r3273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61782388498 123834728448 :=
  path (face J) hinv route15r3273 (by decide +kernel)

/-- Row (2,15), `t = 3513 + 6561z`: buyer `66312236818 + 123834728448z`. -/
def route15r3513 : Chain :=
  ⟨⟨66312236818, 123834728448⟩, 21,
    [⟨⟨5174800372, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨41398402987, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r3513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66312236818 123834728448 :=
  path (face J) hinv route15r3513 (by decide +kernel)

/-- Row (2,15), `t = 3528 + 6561z`: buyer `66595352338 + 123834728448z`. -/
def route15r3528 : Chain :=
  ⟨⟨66595352338, 123834728448⟩, 21,
    [⟨⟨26309274994, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8769758347, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨41575150612, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r3528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66595352338 123834728448 :=
  path (face J) hinv route15r3528 (by decide +kernel)

/-- Row (2,15), `t = 3549 + 6561z`: buyer `66991714066 + 123834728448z`. -/
def route15r3549 : Chain :=
  ⟨⟨66991714066, 123834728448⟩, 21,
    [⟨⟨5299149259, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨9924698386, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨41822597323, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20911298644, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r3549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66991714066 123834728448 :=
  path (face J) hinv route15r3549 (by decide +kernel)

/-- Row (2,15), `t = 3612 + 6561z`: buyer `68180799250 + 123834728448z`. -/
def route15r3612 : Chain :=
  ⟨⟨68180799250, 123834728448⟩, 21,
    [⟨⟨5393207755, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨10641234331, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13467812203, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨10641234322, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨63847405972, 115964116992⟩, false, 32, 32⟩], 21⟩

theorem row15r3612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68180799250 123834728448 :=
  path (face J) hinv route15r3612 (by decide +kernel)

/-- Row (2,15), `t = 3663 + 6561z`: buyer `69143392018 + 123834728448z`. -/
def route15r3663 : Chain :=
  ⟨⟨69143392018, 123834728448⟩, 21,
    [⟨⟨13657953979, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨36421210612, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10791469810, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r3663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69143392018 123834728448 :=
  path (face J) hinv route15r3663 (by decide +kernel)

/-- Row (2,15), `t = 3676 + 6561z`: buyer `69388758802 + 123834728448z`. -/
def route15r3676 : Chain :=
  ⟨⟨69388758802, 123834728448⟩, 21,
    [⟨⟨64978590763, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨21659530258, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r3676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69388758802 123834728448 :=
  path (face J) hinv route15r3676 (by decide +kernel)

/-- Row (2,15), `t = 3791 + 6561z`: buyer `71559311122 + 123834728448z`. -/
def route15r3791 : Chain :=
  ⟨⟨71559311122, 123834728448⟩, 21,
    [⟨⟨12564597835, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨67011188500, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨44674125643, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r3791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71559311122 123834728448 :=
  path (face J) hinv route15r3791 (by decide +kernel)

/-- Row (2,15), `t = 3915 + 6561z`: buyer `73899732754 + 123834728448z`. -/
def route15r3915 : Chain :=
  ⟨⟨73899732754, 123834728448⟩, 21,
    [⟨⟨43792434226, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨304114123, 509607936⟩, true, 21, 21⟩,
     ⟨⟨10948108564, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨46135239346, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r3915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73899732754 123834728448 :=
  path (face J) hinv route15r3915 (by decide +kernel)

/-- Row (2,15), `t = 3930 + 6561z`: buyer `74182848274 + 123834728448z`. -/
def route15r3930 : Chain :=
  ⟨⟨74182848274, 123834728448⟩, 21,
    [⟨⟨46311986971, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r3930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74182848274 123834728448 :=
  path (face J) hinv route15r3930 (by decide +kernel)

/-- Row (2,15), `t = 3984 + 6561z`: buyer `75202064146 + 123834728448z`. -/
def route15r3984 : Chain :=
  ⟨⟨75202064146, 123834728448⟩, 21,
    [⟨⟨5948600779, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨9400258027, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨37601032114, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨8922901204, 14693280768⟩, false, 10, 10⟩,
     ⟨⟨18800516116, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨23474139211, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r3984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75202064146 123834728448 :=
  path (face J) hinv route15r3984 (by decide +kernel)

/-- Row (2,15), `t = 4021 + 6561z`: buyer `75900415762 + 123834728448z`. -/
def route15r4021 : Chain :=
  ⟨⟨75900415762, 123834728448⟩, 21,
    [⟨⟨47384255899, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r4021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75900415762 123834728448 :=
  path (face J) hinv route15r4021 (by decide +kernel)

/-- Row (2,15), `t = 4160 + 6561z`: buyer `78523952914 + 123834728448z`. -/
def route15r4160 : Chain :=
  ⟨⟨78523952914, 123834728448⟩, 21,
    [⟨⟨6211367371, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨9815494123, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨39261976498, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨49022117227, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r4160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78523952914 123834728448 :=
  path (face J) hinv route15r4160 (by decide +kernel)

/-- Row (2,15), `t = 4196 + 6561z`: buyer `79203430162 + 123834728448z`. -/
def route15r4196 : Chain :=
  ⟨⟨79203430162, 123834728448⟩, 21,
    [⟨⟨24723155755, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨46935366130, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨33413947156, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨366682546, 573308928⟩, true, 18, 18⟩,
     ⟨⟨24723155764, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r4196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79203430162 123834728448 :=
  path (face J) hinv route15r4196 (by decide +kernel)

/-- Row (2,15), `t = 4266 + 6561z`: buyer `80524635922 + 123834728448z`. -/
def route15r4266 : Chain :=
  ⟨⟨80524635922, 123834728448⟩, 21,
    [⟨⟨67942661554, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨50271133771, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨50271133780, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r4266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80524635922 123834728448 :=
  path (face J) hinv route15r4266 (by decide +kernel)

/-- Row (2,15), `t = 4353 + 6561z`: buyer `82166705938 + 123834728448z`. -/
def route15r4353 : Chain :=
  ⟨⟨82166705938, 123834728448⟩, 21,
    [⟨⟨6499514827, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨10270838251, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨41083353010, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨25648135003, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r4353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82166705938 123834728448 :=
  path (face J) hinv route15r4353 (by decide +kernel)

/-- Row (2,15), `t = 4461 + 6561z`: buyer `84205137682 + 123834728448z`. -/
def route15r4461 : Chain :=
  ⟨⟨84205137682, 123834728448⟩, 21,
    [⟨⟨6660757963, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨10525642219, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨42102568882, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨16633113643, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13142213227, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r4461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84205137682 123834728448 :=
  path (face J) hinv route15r4461 (by decide +kernel)

/-- Row (2,15), `t = 4605 + 6561z`: buyer `86923046674 + 123834728448z`. -/
def route15r4605 : Chain :=
  ⟨⟨86923046674, 123834728448⟩, 21,
    [⟨⟨30524416939, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨45786625579, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨6783203764, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r4605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86923046674 123834728448 :=
  path (face J) hinv route15r4605 (by decide +kernel)

/-- Row (2,15), `t = 4668 + 6561z`: buyer `88112131858 + 123834728448z`. -/
def route15r4668 : Chain :=
  ⟨⟨88112131858, 123834728448⟩, 21,
    [⟨⟨55007970139, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r4668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88112131858 123834728448 :=
  path (face J) hinv route15r4668 (by decide +kernel)

/-- Row (2,15), `t = 4722 + 6561z`: buyer `89131347730 + 123834728448z`. -/
def route15r4722 : Chain :=
  ⟨⟨89131347730, 123834728448⟩, 21,
    [⟨⟨23474922859, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨27822130795, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r4722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89131347730 123834728448 :=
  path (face J) hinv route15r4722 (by decide +kernel)

/-- Row (2,15), `t = 4794 + 6561z`: buyer `90490302226 + 123834728448z`. -/
def route15r4794 : Chain :=
  ⟨⟨90490302226, 123834728448⟩, 21,
    [⟨⟨7944278932, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14123162548, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r4794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90490302226 123834728448 :=
  path (face J) hinv route15r4794 (by decide +kernel)

/-- Row (2,15), `t = 4931 + 6561z`: buyer `93076090642 + 123834728448z`. -/
def route15r4931 : Chain :=
  ⟨⟨93076090642, 123834728448⟩, 21,
    [⟨⟨8171289163, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨287271883, 382205952⟩, false, 19, 19⟩,
     ⟨⟨20683575730, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨58106945170, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r4931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93076090642 123834728448 :=
  path (face J) hinv route15r4931 (by decide +kernel)

/-- Row (2,15), `t = 4970 + 6561z`: buyer `93812190994 + 123834728448z`. -/
def route15r4970 : Chain :=
  ⟨⟨93812190994, 123834728448⟩, 21,
    [⟨⟨7420690891, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨11726523883, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨46906095538, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2316350395, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨29283244498, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r4970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93812190994 123834728448 :=
  path (face J) hinv route15r4970 (by decide +kernel)

/-- Row (2,15), `t = 5085 + 6561z`: buyer `95982743314 + 123834728448z`. -/
def route15r5085 : Chain :=
  ⟨⟨95982743314, 123834728448⟩, 21,
    [⟨⟨80985439666, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨44941165588, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨67411748683, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨59921554123, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r5085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95982743314 123834728448 :=
  path (face J) hinv route15r5085 (by decide +kernel)

/-- Row (2,15), `t = 5091 + 6561z`: buyer `96095989522 + 123834728448z`. -/
def route15r5091 : Chain :=
  ⟨⟨96095989522, 123834728448⟩, 21,
    [⟨⟨7601342923, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨12011998699, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨48047994802, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨29996126587, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r5091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96095989522 123834728448 :=
  path (face J) hinv route15r5091 (by decide +kernel)

/-- Row (2,15), `t = 5199 + 6561z`: buyer `98134421266 + 123834728448z`. -/
def route15r5199 : Chain :=
  ⟨⟨98134421266, 123834728448⟩, 21,
    [⟨⟨7762586059, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨12266802667, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨49067210674, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨41400459028, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨15316209010, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15316209019, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r5199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98134421266 123834728448 :=
  path (face J) hinv route15r5199 (by decide +kernel)

/-- Row (2,15), `t = 5224 + 6561z`: buyer `98606280466 + 123834728448z`. -/
def route15r5224 : Chain :=
  ⟨⟨98606280466, 123834728448⟩, 21,
    [⟨⟨87650027083, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨61559415451, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r5224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98606280466 123834728448 :=
  path (face J) hinv route15r5224 (by decide +kernel)

/-- Row (2,15), `t = 5315 + 6561z`: buyer `100323847954 + 123834728448z`. -/
def route15r5315 : Chain :=
  ⟨⟨100323847954, 123834728448⟩, 21,
    [⟨⟨62631684379, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r5315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100323847954 123834728448 :=
  path (face J) hinv route15r5315 (by decide +kernel)

/-- Row (2,15), `t = 5415 + 6561z`: buyer `102211284754 + 123834728448z`. -/
def route15r5415 : Chain :=
  ⟨⟨102211284754, 123834728448⟩, 21,
    [⟨⟨86240771506, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨71786252107, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨30284825131, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨31905000955, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨76658463604, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨7976250235, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r5415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102211284754 123834728448 :=
  path (face J) hinv route15r5415 (by decide +kernel)

/-- Row (2,15), `t = 5454 + 6561z`: buyer `102947385106 + 123834728448z`. -/
def route15r5454 : Chain :=
  ⟨⟨102947385106, 123834728448⟩, 21,
    [⟨⟨64269545707, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r5454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102947385106 123834728448 :=
  path (face J) hinv route15r5454 (by decide +kernel)

/-- Row (2,15), `t = 5465 + 6561z`: buyer `103155003154 + 123834728448z`. -/
def route15r5465 : Chain :=
  ⟨⟨103155003154, 123834728448⟩, 21,
    [⟨⟨32199580306, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨61128890866, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨43518517012, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨32199580315, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r5465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103155003154 123834728448 :=
  path (face J) hinv route15r5465 (by decide +kernel)

/-- Row (2,15), `t = 5490 + 6561z`: buyer `103626862354 + 123834728448z`. -/
def route15r5490 : Chain :=
  ⟨⟨103626862354, 123834728448⟩, 21,
    [⟨⟨8197046731, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨12953357803, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨51813431218, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨24260152564, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨32346870004, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r5490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103626862354 123834728448 :=
  path (face J) hinv route15r5490 (by decide +kernel)

/-- Row (2,15), `t = 5550 + 6561z`: buyer `104759324434 + 123834728448z`. -/
def route15r5550 : Chain :=
  ⟨⟨104759324434, 123834728448⟩, 21,
    [⟨⟨8286626251, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨13094915563, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨52379662258, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨65400730507, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r5550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104759324434 123834728448 :=
  path (face J) hinv route15r5550 (by decide +kernel)

/-- Row (2,15), `t = 5560 + 6561z`: buyer `104948068114 + 123834728448z`. -/
def route15r5560 : Chain :=
  ⟨⟨104948068114, 123834728448⟩, 21,
    [⟨⟨65518562251, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16379640532, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨65518562260, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r5560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104948068114 123834728448 :=
  path (face J) hinv route15r5560 (by decide +kernel)

/-- Row (2,15), `t = 5799 + 6561z`: buyer `109459042066 + 123834728448z`. -/
def route15r5799 : Chain :=
  ⟨⟨109459042066, 123834728448⟩, 21,
    [⟨⟨8658381259, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨13682380267, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨54729521074, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨17083685170, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨102502111636, 115964116992⟩, false, 32, 32⟩], 21⟩

theorem row15r5799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109459042066 123834728448 :=
  path (face J) hinv route15r5799 (by decide +kernel)

/-- Row (2,15), `t = 5871 + 6561z`: buyer `110817996562 + 123834728448z`. -/
def route15r5871 : Chain :=
  ⟨⟨110817996562, 123834728448⟩, 21,
    [⟨⟨8765876683, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨13852249579, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨55408998322, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨69183129691, 77309411328⟩, true, 33, 33⟩], 21⟩

theorem row15r5871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110817996562 123834728448 :=
  path (face J) hinv route15r5871 (by decide +kernel)

/-- Row (2,15), `t = 6101 + 6561z`: buyer `115159101202 + 123834728448z`. -/
def route15r6101 : Chain :=
  ⟨⟨115159101202, 123834728448⟩, 21,
    [⟨⟨40439958715, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨48582745876, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨71893259947, 77309411328⟩, false, 33, 33⟩], 21⟩

theorem row15r6101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115159101202 123834728448 :=
  path (face J) hinv route15r6101 (by decide +kernel)

/-- Row (2,15), `t = 6137 + 6561z`: buyer `115838578450 + 123834728448z`. -/
def route15r6137 : Chain :=
  ⟨⟨115838578450, 123834728448⟩, 21,
    [⟨⟨97738800562, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨40678568011, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨36158727124, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r6137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115838578450 123834728448 :=
  path (face J) hinv route15r6137 (by decide +kernel)

/-- Row (2,15), `t = 6264 + 6561z`: buyer `118235623186 + 123834728448z`. -/
def route15r6264 : Chain :=
  ⟨⟨118235623186, 123834728448⟩, 21,
    [⟨⟨70065554482, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨49880653588, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨36906958747, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨36906958738, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r6264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118235623186 123834728448 :=
  path (face J) hinv route15r6264 (by decide +kernel)

/-- Row (2,15), `t = 6316 + 6561z`: buyer `119217090322 + 123834728448z`. -/
def route15r6316 : Chain :=
  ⟨⟨119217090322, 123834728448⟩, 21,
    [⟨⟨100589419954, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨27909990964, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨35323582411, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨74426642578, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨41864986450, 43486543872⟩, false, 29, 29⟩], 21⟩

theorem row15r6316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119217090322 123834728448 :=
  path (face J) hinv route15r6316 (by decide +kernel)

/-- Row (2,15), `t = 6342 + 6561z`: buyer `119707823890 + 123834728448z`. -/
def route15r6342 : Chain :=
  ⟨⟨119707823890, 123834728448⟩, 21,
    [⟨⟨21018657691, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨42037315435, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨11822994955, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨18683251282, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r6342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119707823890 123834728448 :=
  path (face J) hinv route15r6342 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row15
