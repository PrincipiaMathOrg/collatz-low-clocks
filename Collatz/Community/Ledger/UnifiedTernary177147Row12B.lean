import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,12) part B: 909 of 1818 new classes

Formalizes part B of the 1818 new exact face-price Bottom-helper
paths of n-1c839e3623 on row (2,12) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 909 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 11944 mod-59049
classes, whose 35832 lifts are excluded; parents 12457, 14198, 17768, 20365, 22629, 32140, 51060, 51823 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row12B
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,12), `t = 87031 + 177147z`: buyer `205332573970 + 417942208512z`. -/
def route12r87031 : Chain :=
  ⟨⟨205332573970, 417942208512⟩, 18,
    [⟨⟨37981663723, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨200520091, 408146688⟩, false, 8, 8⟩,
     ⟨⟨27039680434, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨85458743380, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r87031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205332573970 417942208512 :=
  path (face J) hinv route12r87031 (by decide +kernel)

/-- Row (2,12), `t = 87085 + 177147z`: buyer `205459975954 + 417942208512z`. -/
def route12r87085 : Chain :=
  ⟨⟨205459975954, 417942208512⟩, 18,
    [⟨⟨28503922555, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨76010460148, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r87085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205459975954 417942208512 :=
  path (face J) hinv route12r87085 (by decide +kernel)

/-- Row (2,12), `t = 87490 + 177147z`: buyer `206415490834 + 417942208512z`. -/
def route12r87490 : Chain :=
  ⟨⟨206415490834, 417942208512⟩, 18,
    [⟨⟨72486098290, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨64432087444, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨152727910795, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r87490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206415490834 417942208512 :=
  path (face J) hinv route12r87490 (by decide +kernel)

/-- Row (2,12), `t = 87616 + 177147z`: buyer `206712762130 + 417942208512z`. -/
def route12r87616 : Chain :=
  ⟨⟨206712762130, 417942208512⟩, 18,
    [⟨⟨48393659899, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨172066346290, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨32262439924, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨64524879892, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨4779620731, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r87616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206712762130 417942208512 :=
  path (face J) hinv route12r87616 (by decide +kernel)

/-- Row (2,12), `t = 87661 + 177147z`: buyer `206818930450 + 417942208512z`. -/
def route12r87661 : Chain :=
  ⟨⟨206818930450, 417942208512⟩, 18,
    [⟨⟨153026417899, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r87661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206818930450 417942208512 :=
  path (face J) hinv route12r87661 (by decide +kernel)

/-- Row (2,12), `t = 87827 + 177147z`: buyer `207210573586 + 417942208512z`. -/
def route12r87827 : Chain :=
  ⟨⟨207210573586, 417942208512⟩, 18,
    [⟨⟨97020405739, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨38329049179, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r87827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207210573586 417942208512 :=
  path (face J) hinv route12r87827 (by decide +kernel)

/-- Row (2,12), `t = 87904 + 177147z`: buyer `207392239378 + 417942208512z`. -/
def route12r87904 : Chain :=
  ⟨⟨207392239378, 417942208512⟩, 18,
    [⟨⟨97105465531, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨202531483, 408146688⟩, false, 8, 8⟩,
     ⟨⟨28771989643, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨76725306100, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r87904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207392239378 417942208512 :=
  path (face J) hinv route12r87904 (by decide +kernel)

/-- Row (2,12), `t = 87967 + 177147z`: buyer `207540875026 + 417942208512z`. -/
def route12r87967 : Chain :=
  ⟨⟨207540875026, 417942208512⟩, 18,
    [⟨⟨175112613298, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨153560588491, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨7198152562, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨10797229108, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨153560588500, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r87967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207540875026 417942208512 :=
  path (face J) hinv route12r87967 (by decide +kernel)

/-- Row (2,12), `t = 88039 + 177147z`: buyer `207710744338 + 417942208512z`. -/
def route12r88039 : Chain :=
  ⟨⟨207710744338, 417942208512⟩, 18,
    [⟨⟨76843137844, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨506534356, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨569851147, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨48627298171, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r88039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207710744338 417942208512 :=
  path (face J) hinv route12r88039 (by decide +kernel)

/-- Row (2,12), `t = 88075 + 177147z`: buyer `207795678994 + 417942208512z`. -/
def route12r88075 : Chain :=
  ⟨⟨207795678994, 417942208512⟩, 18,
    [⟨⟨76874559643, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨9609319954, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨86483879371, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨43241939803, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r88075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207795678994 417942208512 :=
  path (face J) hinv route12r88075 (by decide +kernel)

/-- Row (2,12), `t = 88133 + 177147z`: buyer `207932518162 + 417942208512z`. -/
def route12r88133 : Chain :=
  ⟨⟨207932518162, 417942208512⟩, 18,
    [⟨⟨43270415803, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨46207226251, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨41073090004, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨86540831506, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨153850367323, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r88133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207932518162 417942208512 :=
  path (face J) hinv route12r88133 (by decide +kernel)

/-- Row (2,12), `t = 88240 + 177147z`: buyer `208184962834 + 417942208512z`. -/
def route12r88240 : Chain :=
  ⟨⟨208184962834, 417942208512⟩, 18,
    [⟨⟨154037152459, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨18276869179, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨43322949163, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨154037152468, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r88240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208184962834 417942208512 :=
  path (face J) hinv route12r88240 (by decide +kernel)

/-- Row (2,12), `t = 88309 + 177147z`: buyer `208347754258 + 417942208512z`. -/
def route12r88309 : Chain :=
  ⟨⟨208347754258, 417942208512⟩, 18,
    [⟨⟨175793417650, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨27436741300, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨154157602699, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r88309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208347754258 417942208512 :=
  path (face J) hinv route12r88309 (by decide +kernel)

/-- Row (2,12), `t = 88486 + 177147z`: buyer `208765349650 + 417942208512z`. -/
def route12r88486 : Chain :=
  ⟨⟨208765349650, 417942208512⟩, 18,
    [⟨⟨77233291867, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r88486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208765349650 417942208512 :=
  path (face J) hinv route12r88486 (by decide +kernel)

/-- Row (2,12), `t = 88531 + 177147z`: buyer `208871517970 + 417942208512z`. -/
def route12r88531 : Chain :=
  ⟨⟨208871517970, 417942208512⟩, 18,
    [⟨⟨65198730187, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨5433227515, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨154545138235, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r88531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208871517970 417942208512 :=
  path (face J) hinv route12r88531 (by decide +kernel)

/-- Row (2,12), `t = 88588 + 177147z`: buyer `209005997842 + 417942208512z`. -/
def route12r88588 : Chain :=
  ⟨⟨209005997842, 417942208512⟩, 18,
    [⟨⟨77322320299, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r88588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209005997842 417942208512 :=
  path (face J) hinv route12r88588 (by decide +kernel)

/-- Row (2,12), `t = 88621 + 177147z`: buyer `209083854610 + 417942208512z`. -/
def route12r88621 : Chain :=
  ⟨⟨209083854610, 417942208512⟩, 18,
    [⟨⟨77351123611, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨88207251211, 176319369216⟩, true, 12, 12⟩,
     ⟨⟨123901543540, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨116026684948, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨43510007035, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r88621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209083854610 417942208512 :=
  path (face J) hinv route12r88621 (by decide +kernel)

/-- Row (2,12), `t = 88669 + 177147z`: buyer `209197100818 + 417942208512z`. -/
def route12r88669 : Chain :=
  ⟨⟨209197100818, 417942208512⟩, 18,
    [⟨⟨87067146763, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨87067146772, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨154786038706, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨38696509675, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r88669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209197100818 417942208512 :=
  path (face J) hinv route12r88669 (by decide +kernel)

/-- Row (2,12), `t = 88759 + 177147z`: buyer `209409437458 + 417942208512z`. -/
def route12r88759 : Chain :=
  ⟨⟨209409437458, 417942208512⟩, 18,
    [⟨⟨110306205739, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨77471573851, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r88759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209409437458 417942208512 :=
  path (face J) hinv route12r88759 (by decide +kernel)

/-- Row (2,12), `t = 88966 + 177147z`: buyer `209897811730 + 417942208512z`. -/
def route12r88966 : Chain :=
  ⟨⟨209897811730, 417942208512⟩, 18,
    [⟨⟨73708970923, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨19413062299, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r88966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 209897811730 417942208512 :=
  path (face J) hinv route12r88966 (by decide +kernel)

/-- Row (2,12), `t = 89087 + 177147z`: buyer `210183286546 + 417942208512z`. -/
def route12r89087 : Chain :=
  ⟨⟨210183286546, 417942208512⟩, 18,
    [⟨⟨177342148018, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨155515722715, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨29159198011, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r89087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210183286546 417942208512 :=
  path (face J) hinv route12r89087 (by decide +kernel)

/-- Row (2,12), `t = 89184 + 177147z`: buyer `210412138258 + 417942208512z`. -/
def route12r89184 : Chain :=
  ⟨⟨210412138258, 417942208512⟩, 18,
    [⟨⟨187033011787, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨3648868372, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨155685051316, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r89184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210412138258 417942208512 :=
  path (face J) hinv route12r89184 (by decide +kernel)

/-- Row (2,12), `t = 89202 + 177147z`: buyer `210454605586 + 417942208512z`. -/
def route12r89202 : Chain :=
  ⟨⟨210454605586, 417942208512⟩, 18,
    [⟨⟨187070760523, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨155716473115, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r89202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210454605586 417942208512 :=
  path (face J) hinv route12r89202 (by decide +kernel)

/-- Row (2,12), `t = 89215 + 177147z`: buyer `210485276434 + 417942208512z`. -/
def route12r89215 : Chain :=
  ⟨⟨210485276434, 417942208512⟩, 18,
    [⟨⟨87603281227, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨6929556427, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨155739166642, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨38934791659, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r89215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 210485276434 417942208512 :=
  path (face J) hinv route12r89215 (by decide +kernel)

/-- Row (2,12), `t = 89488 + 177147z`: buyer `211129364242 + 417942208512z`. -/
def route12r89488 : Chain :=
  ⟨⟨211129364242, 417942208512⟩, 18,
    [⟨⟨87871348459, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨39053932651, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r89488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211129364242 417942208512 :=
  path (face J) hinv route12r89488 (by decide +kernel)

/-- Row (2,12), `t = 89512 + 177147z`: buyer `211185987346 + 417942208512z`. -/
def route12r89512 : Chain :=
  ⟨⟨211185987346, 417942208512⟩, 18,
    [⟨⟨78128813170, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨16480296532, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5493432187, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨651808603, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨19532203291, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r89512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211185987346 417942208512 :=
  path (face J) hinv route12r89512 (by decide +kernel)

/-- Row (2,12), `t = 89624 + 177147z`: buyer `211450228498 + 417942208512z`. -/
def route12r89624 : Chain :=
  ⟨⟨211450228498, 417942208512⟩, 18,
    [⟨⟨9778321234, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨183550546, 362797056⟩, false, 11, 11⟩,
     ⟨⟨6961324402, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨198011005012, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r89624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211450228498 417942208512 :=
  path (face J) hinv route12r89624 (by decide +kernel)

/-- Row (2,12), `t = 89761 + 177147z`: buyer `211773452050 + 417942208512z`. -/
def route12r89761 : Chain :=
  ⟨⟨211773452050, 417942208512⟩, 18,
    [⟨⟨178683850162, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨62747689492, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨39173073643, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨49578421330, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r89761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211773452050 417942208512 :=
  path (face J) hinv route12r89761 (by decide +kernel)

/-- Row (2,12), `t = 89860 + 177147z`: buyer `212007022354 + 417942208512z`. -/
def route12r89860 : Chain :=
  ⟨⟨212007022354, 417942208512⟩, 18,
    [⟨⟨156865114459, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8272183771, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨74449653940, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r89860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212007022354 417942208512 :=
  path (face J) hinv route12r89860 (by decide +kernel)

/-- Row (2,12), `t = 90152 + 177147z`: buyer `212695936786 + 417942208512z`. -/
def route12r90152 : Chain :=
  ⟨⟨212695936786, 417942208512⟩, 18,
    [⟨⟨179462196658, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨132785026219, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨39343711474, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r90152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212695936786 417942208512 :=
  path (face J) hinv route12r90152 (by decide +kernel)

/-- Row (2,12), `t = 90187 + 177147z`: buyer `212778512146 + 417942208512z`. -/
def route12r90187 : Chain :=
  ⟨⟨212778512146, 417942208512⟩, 18,
    [⟨⟨37360287451, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨7379809867, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨19679492980, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r90187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212778512146 417942208512 :=
  path (face J) hinv route12r90187 (by decide +kernel)

/-- Row (2,12), `t = 90226 + 177147z`: buyer `212870524690 + 417942208512z`. -/
def route12r90226 : Chain :=
  ⟨⟨212870524690, 417942208512⟩, 18,
    [⟨⟨78752012203, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨49835257723, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r90226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 212870524690 417942208512 :=
  path (face J) hinv route12r90226 (by decide +kernel)

/-- Row (2,12), `t = 90457 + 177147z`: buyer `213415522066 + 417942208512z`. -/
def route12r90457 : Chain :=
  ⟨⟨213415522066, 417942208512⟩, 18,
    [⟨⟨157907270827, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3122677963, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨39476817748, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨78953634964, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨199851389659, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r90457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213415522066 417942208512 :=
  path (face J) hinv route12r90457 (by decide +kernel)

/-- Row (2,12), `t = 90460 + 177147z`: buyer `213422599954 + 417942208512z`. -/
def route12r90460 : Chain :=
  ⟨⟨213422599954, 417942208512⟩, 18,
    [⟨⟨24982252210, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1387902907, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨19739063476, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r90460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213422599954 417942208512 :=
  path (face J) hinv route12r90460 (by decide +kernel)

/-- Row (2,12), `t = 90526 + 177147z`: buyer `213578313490 + 417942208512z`. -/
def route12r90526 : Chain :=
  ⟨⟨213578313490, 417942208512⟩, 18,
    [⟨⟨100001917243, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨26697289204, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨33333972436, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨158027721076, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r90526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213578313490 417942208512 :=
  path (face J) hinv route12r90526 (by decide +kernel)

/-- Row (2,12), `t = 90646 + 177147z`: buyer `213861429010 + 417942208512z`. -/
def route12r90646 : Chain :=
  ⟨⟨213861429010, 417942208512⟩, 18,
    [⟨⟨158237199730, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨660066139, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨37550429236, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r90646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213861429010 417942208512 :=
  path (face J) hinv route12r90646 (by decide +kernel)

/-- Row (2,12), `t = 90647 + 177147z`: buyer `213863788306 + 417942208512z`. -/
def route12r90647 : Chain :=
  ⟨⟨213863788306, 417942208512⟩, 18,
    [⟨⟨56326265227, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨79119472699, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r90647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213863788306 417942208512 :=
  path (face J) hinv route12r90647 (by decide +kernel)

/-- Row (2,12), `t = 90659 + 177147z`: buyer `213892099858 + 417942208512z`. -/
def route12r90659 : Chain :=
  ⟨⟨213892099858, 417942208512⟩, 18,
    [⟨⟨25037209675, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨158259893266, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r90659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 213892099858 417942208512 :=
  path (face J) hinv route12r90659 (by decide +kernel)

/-- Row (2,12), `t = 90743 + 177147z`: buyer `214090280722 + 417942208512z`. -/
def route12r90743 : Chain :=
  ⟨⟨214090280722, 417942208512⟩, 18,
    [⟨⟨180638674354, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨44551836091, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨991158706, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨118804896244, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨158406528331, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r90743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214090280722 417942208512 :=
  path (face J) hinv route12r90743 (by decide +kernel)

/-- Row (2,12), `t = 90799 + 177147z`: buyer `214222401298 + 417942208512z`. -/
def route12r90799 : Chain :=
  ⟨⟨214222401298, 417942208512⟩, 18,
    [⟨⟨84631072114, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨14859776683, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨158504285044, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r90799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214222401298 417942208512 :=
  path (face J) hinv route12r90799 (by decide +kernel)

/-- Row (2,12), `t = 90970 + 177147z`: buyer `214625840914 + 417942208512z`. -/
def route12r90970 : Chain :=
  ⟨⟨214625840914, 417942208512⟩, 18,
    [⟨⟨181090553266, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨100492391899, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨178653141163, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨158802792139, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r90970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214625840914 417942208512 :=
  path (face J) hinv route12r90970 (by decide +kernel)

/-- Row (2,12), `t = 91016 + 177147z`: buyer `214734368530 + 417942208512z`. -/
def route12r91016 : Chain :=
  ⟨⟨214734368530, 417942208512⟩, 18,
    [⟨⟨178743478834, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨75407404978, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨158883092299, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r91016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214734368530 417942208512 :=
  path (face J) hinv route12r91016 (by decide +kernel)

/-- Row (2,12), `t = 91072 + 177147z`: buyer `214866489106 + 417942208512z`. -/
def route12r91072 : Chain :=
  ⟨⟨214866489106, 417942208512⟩, 18,
    [⟨⟨181293600178, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨150907602763, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨39745212274, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨158980849012, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨152966475154, 297538935552⟩, true, 8, 8⟩], 18⟩

theorem row12r91072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214866489106 417942208512 :=
  path (face J) hinv route12r91072 (by decide +kernel)

/-- Row (2,12), `t = 91105 + 177147z`: buyer `214944345874 + 417942208512z`. -/
def route12r91105 : Chain :=
  ⟨⟨214944345874, 417942208512⟩, 18,
    [⟨⟨63687213586, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨159038455627, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨79519227796, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨7454927602, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨201283045426, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r91105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 214944345874 417942208512 :=
  path (face J) hinv route12r91105 (by decide +kernel)

/-- Row (2,12), `t = 91134 + 177147z`: buyer `215012765458 + 417942208512z`. -/
def route12r91134 : Chain :=
  ⟨⟨215012765458, 417942208512⟩, 18,
    [⟨⟨14157219124, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2796487723, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨159089079826, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨79544539828, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r91134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215012765458 417942208512 :=
  path (face J) hinv route12r91134 (by decide +kernel)

/-- Row (2,12), `t = 91189 + 177147z`: buyer `215142526738 + 417942208512z`. -/
def route12r91189 : Chain :=
  ⟨⟨215142526738, 417942208512⟩, 18,
    [⟨⟨113326104619, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨2487267028, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3730900564, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨89541613522, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r91189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215142526738 417942208512 :=
  path (face J) hinv route12r91189 (by decide +kernel)

/-- Row (2,12), `t = 91258 + 177147z`: buyer `215305318162 + 417942208512z`. -/
def route12r91258 : Chain :=
  ⟨⟨215305318162, 417942208512⟩, 18,
    [⟨⟨179218733554, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨16801756210, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨29869789204, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨39826385236, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r91258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215305318162 417942208512 :=
  path (face J) hinv route12r91258 (by decide +kernel)

/-- Row (2,12), `t = 91378 + 177147z`: buyer `215588433682 + 417942208512z`. -/
def route12r91378 : Chain :=
  ⟨⟨215588433682, 417942208512⟩, 18,
    [⟨⟨159515019604, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1246211083, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨159515019595, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨25235774587, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r91378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215588433682 417942208512 :=
  path (face J) hinv route12r91378 (by decide +kernel)

/-- Row (2,12), `t = 91407 + 177147z`: buyer `215656853266 + 417942208512z`. -/
def route12r91407 : Chain :=
  ⟨⟨215656853266, 417942208512⟩, 18,
    [⟨⟨44877837268, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨29918558260, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨79782821812, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r91407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215656853266 417942208512 :=
  path (face J) hinv route12r91407 (by decide +kernel)

/-- Row (2,12), `t = 91420 + 177147z`: buyer `215687524114 + 417942208512z`. -/
def route12r91420 : Chain :=
  ⟨⟨215687524114, 417942208512⟩, 18,
    [⟨⟨113613181426, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨79794168571, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r91420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215687524114 417942208512 :=
  path (face J) hinv route12r91420 (by decide +kernel)

/-- Row (2,12), `t = 91447 + 177147z`: buyer `215751225106 + 417942208512z`. -/
def route12r91447 : Chain :=
  ⟨⟨215751225106, 417942208512⟩, 18,
    [⟨⟨85235051890, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨79817734603, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨159635469844, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨202038641524, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r91447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215751225106 417942208512 :=
  path (face J) hinv route12r91447 (by decide +kernel)

/-- Row (2,12), `t = 91470 + 177147z`: buyer `215805488914 + 417942208512z`. -/
def route12r91470 : Chain :=
  ⟨⟨215805488914, 417942208512⟩, 18,
    [⟨⟨182085881266, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨159675619915, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2105098507, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨159675619924, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r91470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215805488914 417942208512 :=
  path (face J) hinv route12r91470 (by decide +kernel)

/-- Row (2,12), `t = 91531 + 177147z`: buyer `215949405970 + 417942208512z`. -/
def route12r91531 : Chain :=
  ⟨⟨215949405970, 417942208512⟩, 18,
    [⟨⟨44938717003, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨59918289355, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨39945526228, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r91531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 215949405970 417942208512 :=
  path (face J) hinv route12r91531 (by decide +kernel)

/-- Row (2,12), `t = 91650 + 177147z`: buyer `216230162194 + 417942208512z`. -/
def route12r91650 : Chain :=
  ⟨⟨216230162194, 417942208512⟩, 18,
    [⟨⟨192204588619, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨56949507739, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨151865353972, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨79994918962, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r91650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216230162194 417942208512 :=
  path (face J) hinv route12r91650 (by decide +kernel)

/-- Row (2,12), `t = 91804 + 177147z`: buyer `216593493778 + 417942208512z`. -/
def route12r91804 : Chain :=
  ⟨⟨216593493778, 417942208512⟩, 18,
    [⟨⟨45072750619, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨14261300011, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨120194001748, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨40064667220, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r91804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216593493778 417942208512 :=
  path (face J) hinv route12r91804 (by decide +kernel)

/-- Row (2,12), `t = 91853 + 177147z`: buyer `216709099282 + 417942208512z`. -/
def route12r91853 : Chain :=
  ⟨⟨216709099282, 417942208512⟩, 18,
    [⟨⟨42806735659, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨20043025714, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨160344206002, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r91853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216709099282 417942208512 :=
  path (face J) hinv route12r91853 (by decide +kernel)

/-- Row (2,12), `t = 91868 + 177147z`: buyer `216744488722 + 417942208512z`. -/
def route12r91868 : Chain :=
  ⟨⟨216744488722, 417942208512⟩, 18,
    [⟨⟨182878162354, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨160370390827, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3758681035, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨160370390836, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r91868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216744488722 417942208512 :=
  path (face J) hinv route12r91868 (by decide +kernel)

/-- Row (2,12), `t = 91886 + 177147z`: buyer `216786956050 + 417942208512z`. -/
def route12r91886 : Chain :=
  ⟨⟨216786956050, 417942208512⟩, 18,
    [⟨⟨6344017003, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨5352764347, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨160401812635, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r91886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216786956050 417942208512 :=
  path (face J) hinv route12r91886 (by decide +kernel)

/-- Row (2,12), `t = 92249 + 177147z`: buyer `217643380498 + 417942208512z`. -/
def route12r92249 : Chain :=
  ⟨⟨217643380498, 417942208512⟩, 18,
    [⟨⟨80517742795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10747821268, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨203810536468, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r92249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 217643380498 417942208512 :=
  path (face J) hinv route12r92249 (by decide +kernel)

/-- Row (2,12), `t = 92266 + 177147z`: buyer `217683488530 + 417942208512z`. -/
def route12r92266 : Chain :=
  ⟨⟨217683488530, 417942208512⟩, 18,
    [⟨⟨25481011915, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨50962023892, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨161065161748, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r92266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 217683488530 417942208512 :=
  path (face J) hinv route12r92266 (by decide +kernel)

/-- Row (2,12), `t = 92476 + 177147z`: buyer `218178940690 + 417942208512z`. -/
def route12r92476 : Chain :=
  ⟨⟨218178940690, 417942208512⟩, 18,
    [⟨⟨80715874699, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨45402679243, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨7182845803, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨80715874708, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r92476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218178940690 417942208512 :=
  path (face J) hinv route12r92476 (by decide +kernel)

/-- Row (2,12), `t = 92483 + 177147z`: buyer `218195455762 + 417942208512z`. -/
def route12r92483 : Chain :=
  ⟨⟨218195455762, 417942208512⟩, 18,
    [⟨⟨161443969003, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r92483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218195455762 417942208512 :=
  path (face J) hinv route12r92483 (by decide +kernel)

/-- Row (2,12), `t = 92756 + 177147z`: buyer `218839543570 + 417942208512z`. -/
def route12r92756 : Chain :=
  ⟨⟨218839543570, 417942208512⟩, 18,
    [⟨⟨161920532971, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r92756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 218839543570 417942208512 :=
  path (face J) hinv route12r92756 (by decide +kernel)

/-- Row (2,12), `t = 92881 + 177147z`: buyer `219134455570 + 417942208512z`. -/
def route12r92881 : Chain :=
  ⟨⟨219134455570, 417942208512⟩, 18,
    [⟨⟨51301710676, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨162138739915, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r92881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 219134455570 417942208512 :=
  path (face J) hinv route12r92881 (by decide +kernel)

/-- Row (2,12), `t = 93265 + 177147z`: buyer `220040425234 + 417942208512z`. -/
def route12r93265 : Chain :=
  ⟨⟨220040425234, 417942208512⟩, 18,
    [⟨⟨51513807826, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨25756903819, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨61053401899, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨81404535826, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r93265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220040425234 417942208512 :=
  path (face J) hinv route12r93265 (by decide +kernel)

/-- Row (2,12), `t = 93292 + 177147z`: buyer `220104126226 + 417942208512z`. -/
def route12r93292 : Chain :=
  ⟨⟨220104126226, 417942208512⟩, 18,
    [⟨⟨65216037394, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨81428102164, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨77293081108, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨214945435, 408146688⟩, true, 8, 8⟩,
     ⟨⟨206114883634, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r93292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220104126226 417942208512 :=
  path (face J) hinv route12r93292 (by decide +kernel)

/-- Row (2,12), `t = 93341 + 177147z`: buyer `220219731730 + 417942208512z`. -/
def route12r93341 : Chain :=
  ⟨⟨220219731730, 417942208512⟩, 18,
    [⟨⟨185810398642, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨81470870731, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨42480658, 80621568⟩, false, 12, 12⟩,
     ⟨⟨19333419508, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨206223141556, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r93341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220219731730 417942208512 :=
  path (face J) hinv route12r93341 (by decide +kernel)

/-- Row (2,12), `t = 93655 + 177147z`: buyer `220960550674 + 417942208512z`. -/
def route12r93655 : Chain :=
  ⟨⟨220960550674, 417942208512⟩, 18,
    [⟨⟨186435464626, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨29097685684, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨38796914251, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨40872469330, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r93655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220960550674 417942208512 :=
  path (face J) hinv route12r93655 (by decide +kernel)

/-- Row (2,12), `t = 93700 + 177147z`: buyer `221066718994 + 417942208512z`. -/
def route12r93700 : Chain :=
  ⟨⟨221066718994, 417942208512⟩, 18,
    [⟨⟨104920337332, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨155262222388, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨122676323851, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨163568431819, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r93700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221066718994 417942208512 :=
  path (face J) hinv route12r93700 (by decide +kernel)

/-- Row (2,12), `t = 93743 + 177147z`: buyer `221168168722 + 417942208512z`. -/
def route12r93743 : Chain :=
  ⟨⟨221168168722, 417942208512⟩, 18,
    [⟨⟨163643494996, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨8629637419, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨58250052667, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r93743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221168168722 417942208512 :=
  path (face J) hinv route12r93743 (by decide +kernel)

/-- Row (2,12), `t = 93756 + 177147z`: buyer `221198839570 + 417942208512z`. -/
def route12r93756 : Chain :=
  ⟨⟨221198839570, 417942208512⟩, 18,
    [⟨⟨196621190731, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨138093346738, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨163666188532, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r93756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221198839570 417942208512 :=
  path (face J) hinv route12r93756 (by decide +kernel)

/-- Row (2,12), `t = 93969 + 177147z`: buyer `221701369618 + 417942208512z`. -/
def route12r93969 : Chain :=
  ⟨⟨221701369618, 417942208512⟩, 18,
    [⟨⟨82019006578, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12975663124, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨155707957810, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r93969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221701369618 417942208512 :=
  path (face J) hinv route12r93969 (by decide +kernel)

/-- Row (2,12), `t = 94091 + 177147z`: buyer `221989203730 + 417942208512z`. -/
def route12r94091 : Chain :=
  ⟨⟨221989203730, 417942208512⟩, 18,
    [⟨⟨21924859627, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21924859636, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨82125491572, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r94091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 221989203730 417942208512 :=
  path (face J) hinv route12r94091 (by decide +kernel)

/-- Row (2,12), `t = 94177 + 177147z`: buyer `222192103186 + 417942208512z`. -/
def route12r94177 : Chain :=
  ⟨⟨222192103186, 417942208512⟩, 18,
    [⟨⟨164401109515, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r94177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222192103186 417942208512 :=
  path (face J) hinv route12r94177 (by decide +kernel)

/-- Row (2,12), `t = 94249 + 177147z`: buyer `222361972498 + 417942208512z`. -/
def route12r94249 : Chain :=
  ⟨⟨222361972498, 417942208512⟩, 18,
    [⟨⟨187617914290, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨82263398356, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨92546323156, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r94249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222361972498 417942208512 :=
  path (face J) hinv route12r94249 (by decide +kernel)

/-- Row (2,12), `t = 94334 + 177147z`: buyer `222562512658 + 417942208512z`. -/
def route12r94334 : Chain :=
  ⟨⟨222562512658, 417942208512⟩, 18,
    [⟨⟨92629787284, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨52104255346, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨82337588722, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r94334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222562512658 417942208512 :=
  path (face J) hinv route12r94334 (by decide +kernel)

/-- Row (2,12), `t = 94348 + 177147z`: buyer `222595542802 + 417942208512z`. -/
def route12r94348 : Chain :=
  ⟨⟨222595542802, 417942208512⟩, 18,
    [⟨⟨164699616619, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r94348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222595542802 417942208512 :=
  path (face J) hinv route12r94348 (by decide +kernel)

/-- Row (2,12), `t = 94798 + 177147z`: buyer `223657226002 + 417942208512z`. -/
def route12r94798 : Chain :=
  ⟨⟨223657226002, 417942208512⟩, 18,
    [⟨⟨78540809131, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨17453513035, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨17453513179, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨82742580811, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r94798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 223657226002 417942208512 :=
  path (face J) hinv route12r94798 (by decide +kernel)

/-- Row (2,12), `t = 95034 + 177147z`: buyer `224214019858 + 417942208512z`. -/
def route12r95034 : Chain :=
  ⟨⟨224214019858, 417942208512⟩, 18,
    [⟨⟨199301350987, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨26245445428, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨41474284084, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r95034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224214019858 417942208512 :=
  path (face J) hinv route12r95034 (by decide +kernel)

/-- Row (2,12), `t = 95083 + 177147z`: buyer `224329625362 + 417942208512z`. -/
def route12r95083 : Chain :=
  ⟨⟨224329625362, 417942208512⟩, 18,
    [⟨⟨5835328363, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨70023940372, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨165982673458, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r95083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224329625362 417942208512 :=
  path (face J) hinv route12r95083 (by decide +kernel)

/-- Row (2,12), `t = 95344 + 177147z`: buyer `224945401618 + 417942208512z`. -/
def route12r95344 : Chain :=
  ⟨⟨224945401618, 417942208512⟩, 18,
    [⟨⟨62414358580, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨83219144779, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r95344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224945401618 417942208512 :=
  path (face J) hinv route12r95344 (by decide +kernel)

/-- Row (2,12), `t = 95356 + 177147z`: buyer `224973713170 + 417942208512z`. -/
def route12r95356 : Chain :=
  ⟨⟨224973713170, 417942208512⟩, 18,
    [⟨⟨189821570482, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨29626167988, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨166459237426, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r95356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 224973713170 417942208512 :=
  path (face J) hinv route12r95356 (by decide +kernel)

/-- Row (2,12), `t = 95446 + 177147z`: buyer `225186049810 + 417942208512z`. -/
def route12r95446 : Chain :=
  ⟨⟨225186049810, 417942208512⟩, 18,
    [⟨⟨83308173211, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r95446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225186049810 417942208512 :=
  path (face J) hinv route12r95446 (by decide +kernel)

/-- Row (2,12), `t = 95713 + 177147z`: buyer `225815981842 + 417942208512z`. -/
def route12r95713 : Chain :=
  ⟨⟨225815981842, 417942208512⟩, 18,
    [⟨⟨167082436459, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨39649445371, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r95713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225815981842 417942208512 :=
  path (face J) hinv route12r95713 (by decide +kernel)

/-- Row (2,12), `t = 95769 + 177147z`: buyer `225948102418 + 417942208512z`. -/
def route12r95769 : Chain :=
  ⟨⟨225948102418, 417942208512⟩, 18,
    [⟨⟨11754857332, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨167180193172, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r95769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225948102418 417942208512 :=
  path (face J) hinv route12r95769 (by decide +kernel)

/-- Row (2,12), `t = 95992 + 177147z`: buyer `226474225426 + 417942208512z`. -/
def route12r95992 : Chain :=
  ⟨⟨226474225426, 417942208512⟩, 18,
    [⟨⟨67103474194, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨83784737170, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨212080115476, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨83784737179, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r95992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 226474225426 417942208512 :=
  path (face J) hinv route12r95992 (by decide +kernel)

/-- Row (2,12), `t = 96229 + 177147z`: buyer `227033378578 + 417942208512z`. -/
def route12r96229 : Chain :=
  ⟨⟨227033378578, 417942208512⟩, 18,
    [⟨⟨83991597355, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨9965799883, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨7474349899, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨8408643643, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨83991597364, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r96229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227033378578 417942208512 :=
  path (face J) hinv route12r96229 (by decide +kernel)

/-- Row (2,12), `t = 96413 + 177147z`: buyer `227467489042 + 417942208512z`. -/
def route12r96413 : Chain :=
  ⟨⟨227467489042, 417942208512⟩, 18,
    [⟨⟨191925693874, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨47981423467, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨213010250356, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨1053090226, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨84152197675, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r96413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227467489042 417942208512 :=
  path (face J) hinv route12r96413 (by decide +kernel)

/-- Row (2,12), `t = 96458 + 177147z`: buyer `227573657362 + 417942208512z`. -/
def route12r96458 : Chain :=
  ⟨⟨227573657362, 417942208512⟩, 18,
    [⟨⟨192015273394, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨189430818571, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨84191474827, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨168382949851, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r96458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227573657362 417942208512 :=
  path (face J) hinv route12r96458 (by decide +kernel)

/-- Row (2,12), `t = 96472 + 177147z`: buyer `227606687506 + 417942208512z`. -/
def route12r96472 : Chain :=
  ⟨⟨227606687506, 417942208512⟩, 18,
    [⟨⟨21050923627, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17761716811, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨213140601739, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r96472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227606687506 417942208512 :=
  path (face J) hinv route12r96472 (by decide +kernel)

/-- Row (2,12), `t = 96500 + 177147z`: buyer `227672747794 + 417942208512z`. -/
def route12r96500 : Chain :=
  ⟨⟨227672747794, 417942208512⟩, 18,
    [⟨⟨53300615851, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨94756650580, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨5264258356, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨213202463410, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r96500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227672747794 417942208512 :=
  path (face J) hinv route12r96500 (by decide +kernel)

/-- Row (2,12), `t = 96532 + 177147z`: buyer `227748245266 + 417942208512z`. -/
def route12r96532 : Chain :=
  ⟨⟨227748245266, 417942208512⟩, 18,
    [⟨⟨79977435922, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨168512128363, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r96532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227748245266 417942208512 :=
  path (face J) hinv route12r96532 (by decide +kernel)

/-- Row (2,12), `t = 96583 + 177147z`: buyer `227868569362 + 417942208512z`. -/
def route12r96583 : Chain :=
  ⟨⟨227868569362, 417942208512⟩, 18,
    [⟨⟨213385839067, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨168601156795, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r96583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 227868569362 417942208512 :=
  path (face J) hinv route12r96583 (by decide +kernel)

/-- Row (2,12), `t = 96775 + 177147z`: buyer `228321554194 + 417942208512z`. -/
def route12r96775 : Chain :=
  ⟨⟨228321554194, 417942208512⟩, 18,
    [⟨⟨67650830866, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨160357525012, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨90201107890, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨8456353867, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨14681170, 26873856⟩, true, 12, 12⟩,
     ⟨⟨84468161332, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r96775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228321554194 417942208512 :=
  path (face J) hinv route12r96775 (by decide +kernel)

/-- Row (2,12), `t = 96805 + 177147z`: buyer `228392333074 + 417942208512z`. -/
def route12r96805 : Chain :=
  ⟨⟨228392333074, 417942208512⟩, 18,
    [⟨⟨192706031026, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨47528069716, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨63370759627, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨168988692331, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r96805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228392333074 417942208512 :=
  path (face J) hinv route12r96805 (by decide +kernel)

/-- Row (2,12), `t = 96838 + 177147z`: buyer `228470189842 + 417942208512z`. -/
def route12r96838 : Chain :=
  ⟨⟨228470189842, 417942208512⟩, 18,
    [⟨⟨135389742130, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨15848090452, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨169046298964, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r96838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228470189842 417942208512 :=
  path (face J) hinv route12r96838 (by decide +kernel)

/-- Row (2,12), `t = 97111 + 177147z`: buyer `229114277650 + 417942208512z`. -/
def route12r97111 : Chain :=
  ⟨⟨229114277650, 417942208512⟩, 18,
    [⟨⟨120685710034, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨23839152571, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨169522862932, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r97111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229114277650 417942208512 :=
  path (face J) hinv route12r97111 (by decide +kernel)

/-- Row (2,12), `t = 97129 + 177147z`: buyer `229156744978 + 417942208512z`. -/
def route12r97129 : Chain :=
  ⟨⟨229156744978, 417942208512⟩, 18,
    [⟨⟨193351003570, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨60354039826, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨23843571220, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨169554284731, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r97129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229156744978 417942208512 :=
  path (face J) hinv route12r97129 (by decide +kernel)

/-- Row (2,12), `t = 97163 + 177147z`: buyer `229236961042 + 417942208512z`. -/
def route12r97163 : Chain :=
  ⟨⟨229236961042, 417942208512⟩, 18,
    [⟨⟨84806818507, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨50941546930, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨26833407346, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨214667259355, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r97163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229236961042 417942208512 :=
  path (face J) hinv route12r97163 (by decide +kernel)

/-- Row (2,12), `t = 97453 + 177147z`: buyer `229921156882 + 417942208512z`. -/
def route12r97453 : Chain :=
  ⟨⟨229921156882, 417942208512⟩, 18,
    [⟨⟨215307969499, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨63794953675, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨45416524843, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨170119877131, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r97453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 229921156882 417942208512 :=
  path (face J) hinv route12r97453 (by decide +kernel)

/-- Row (2,12), `t = 97630 + 177147z`: buyer `230338752274 + 417942208512z`. -/
def route12r97630 : Chain :=
  ⟨⟨230338752274, 417942208512⟩, 18,
    [⟨⟨45499012795, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨85214429083, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r97630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230338752274 417942208512 :=
  path (face J) hinv route12r97630 (by decide +kernel)

/-- Row (2,12), `t = 97675 + 177147z`: buyer `230444920594 + 417942208512z`. -/
def route12r97675 : Chain :=
  ⟨⟨230444920594, 417942208512⟩, 18,
    [⟨⟨170507412667, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r97675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230444920594 417942208512 :=
  path (face J) hinv route12r97675 (by decide +kernel)

/-- Row (2,12), `t = 97879 + 177147z`: buyer `230926216978 + 417942208512z`. -/
def route12r97879 : Chain :=
  ⟨⟨230926216978, 417942208512⟩, 18,
    [⟨⟨170863526386, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3378892978, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨81093431476, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r97879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 230926216978 417942208512 :=
  path (face J) hinv route12r97879 (by decide +kernel)

/-- Row (2,12), `t = 97948 + 177147z`: buyer `231089008402 + 417942208512z`. -/
def route12r97948 : Chain :=
  ⟨⟨231089008402, 417942208512⟩, 18,
    [⟨⟨108200797714, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨170983976635, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r97948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231089008402 417942208512 :=
  path (face J) hinv route12r97948 (by decide +kernel)

/-- Row (2,12), `t = 98055 + 177147z`: buyer `231341453074 + 417942208512z`. -/
def route12r98055 : Chain :=
  ⟨⟨231341453074, 417942208512⟩, 18,
    [⟨⟨36106332562, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨171170761780, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r98055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231341453074 417942208512 :=
  path (face J) hinv route12r98055 (by decide +kernel)

/-- Row (2,12), `t = 98272 + 177147z`: buyer `231853420306 + 417942208512z`. -/
def route12r98272 : Chain :=
  ⟨⟨231853420306, 417942208512⟩, 18,
    [⟨⟨195626323378, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨30532137652, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨171549569035, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r98272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231853420306 417942208512 :=
  path (face J) hinv route12r98272 (by decide +kernel)

/-- Row (2,12), `t = 98328 + 177147z`: buyer `231985540882 + 417942208512z`. -/
def route12r98328 : Chain :=
  ⟨⟨231985540882, 417942208512⟩, 18,
    [⟨⟨206209369675, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨13577571604, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨171647325748, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r98328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 231985540882 417942208512 :=
  path (face J) hinv route12r98328 (by decide +kernel)

/-- Row (2,12), `t = 98438 + 177147z`: buyer `232245063442 + 417942208512z`. -/
def route12r98438 : Chain :=
  ⟨⟨232245063442, 417942208512⟩, 18,
    [⟨⟨64439755444, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨72494724916, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨171839347858, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r98438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 232245063442 417942208512 :=
  path (face J) hinv route12r98438 (by decide +kernel)

/-- Row (2,12), `t = 98711 + 177147z`: buyer `232889151250 + 417942208512z`. -/
def route12r98711 : Chain :=
  ⟨⟨232889151250, 417942208512⟩, 18,
    [⟨⟨21539488978, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨172315911826, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r98711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 232889151250 417942208512 :=
  path (face J) hinv route12r98711 (by decide +kernel)

/-- Row (2,12), `t = 99337 + 177147z`: buyer `234366070546 + 417942208512z`. -/
def route12r99337 : Chain :=
  ⟨⟨234366070546, 417942208512⟩, 18,
    [⟨⟨197746372018, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨86704346098, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨54867594034, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨82301391028, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r99337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234366070546 417942208512 :=
  path (face J) hinv route12r99337 (by decide +kernel)

/-- Row (2,12), `t = 99370 + 177147z`: buyer `234443927314 + 417942208512z`. -/
def route12r99370 : Chain :=
  ⟨⟨234443927314, 417942208512⟩, 18,
    [⟨⟨164657463355, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨86733149419, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r99370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 234443927314 417942208512 :=
  path (face J) hinv route12r99370 (by decide +kernel)

/-- Row (2,12), `t = 99739 + 177147z`: buyer `235314507538 + 417942208512z`. -/
def route12r99739 : Chain :=
  ⟨⟨235314507538, 417942208512⟩, 18,
    [⟨⟨97937125723, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨220358533042, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨174110445739, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r99739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235314507538 417942208512 :=
  path (face J) hinv route12r99739 (by decide +kernel)

/-- Row (2,12), `t = 99801 + 177147z`: buyer `235460783890 + 417942208512z`. -/
def route12r99801 : Chain :=
  ⟨⟨235460783890, 417942208512⟩, 18,
    [⟨⟨87109338187, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨21777334516, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨32666001778, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨165371634226, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r99801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235460783890 417942208512 :=
  path (face J) hinv route12r99801 (by decide +kernel)

/-- Row (2,12), `t = 99892 + 177147z`: buyer `235675479826 + 417942208512z`. -/
def route12r99892 : Chain :=
  ⟨⟨235675479826, 417942208512⟩, 18,
    [⟨⟨174377531035, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨3448383787, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨98087361211, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r99892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235675479826 417942208512 :=
  path (face J) hinv route12r99892 (by decide +kernel)

/-- Row (2,12), `t = 99926 + 177147z`: buyer `235755695890 + 417942208512z`. -/
def route12r99926 : Chain :=
  ⟨⟨235755695890, 417942208512⟩, 18,
    [⟨⟨87218441659, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨52390154674, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨147181119922, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨73590560155, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r99926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235755695890 417942208512 :=
  path (face J) hinv route12r99926 (by decide +kernel)

/-- Row (2,12), `t = 99928 + 177147z`: buyer `235760414482 + 417942208512z`. -/
def route12r99928 : Chain :=
  ⟨⟨235760414482, 417942208512⟩, 18,
    [⟨⟨110388049579, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨43610093659, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r99928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235760414482 417942208512 :=
  path (face J) hinv route12r99928 (by decide +kernel)

/-- Row (2,12), `t = 99982 + 177147z`: buyer `235887816466 + 417942208512z`. -/
def route12r99982 : Chain :=
  ⟨⟨235887816466, 417942208512⟩, 18,
    [⟨⟨41417888212, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨55223851060, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨431436340, 764411904⟩, true, 20, 20⟩,
     ⟨⟨87267320020, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r99982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235887816466 417942208512 :=
  path (face J) hinv route12r99982 (by decide +kernel)

/-- Row (2,12), `t = 100022 + 177147z`: buyer `235982188306 + 417942208512z`. -/
def route12r100022 : Chain :=
  ⟨⟨235982188306, 417942208512⟩, 18,
    [⟨⟨111999358900, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨174604466260, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨32738337451, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨55245944404, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r100022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 235982188306 417942208512 :=
  path (face J) hinv route12r100022 (by decide +kernel)

/-- Row (2,12), `t = 100087 + 177147z`: buyer `236135542546 + 417942208512z`. -/
def route12r100087 : Chain :=
  ⟨⟨236135542546, 417942208512⟩, 18,
    [⟨⟨87358966930, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41461384699, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r100087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236135542546 417942208512 :=
  path (face J) hinv route12r100087 (by decide +kernel)

/-- Row (2,12), `t = 100247 + 177147z`: buyer `236513029906 + 417942208512z`. -/
def route12r100247 : Chain :=
  ⟨⟨236513029906, 417942208512⟩, 18,
    [⟨⟨23359311595, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨93437246386, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨52558451092, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨43749309691, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r100247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236513029906 417942208512 :=
  path (face J) hinv route12r100247 (by decide +kernel)

/-- Row (2,12), `t = 100285 + 177147z`: buyer `236602683154 + 417942208512z`. -/
def route12r100285 : Chain :=
  ⟨⟨236602683154, 417942208512⟩, 18,
    [⟨⟨55391208859, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨43765893298, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨41543406667, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨175063573675, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r100285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236602683154 417942208512 :=
  path (face J) hinv route12r100285 (by decide +kernel)

/-- Row (2,12), `t = 100369 + 177147z`: buyer `236800864018 + 417942208512z`. -/
def route12r100369 : Chain :=
  ⟨⟨236800864018, 417942208512⟩, 18,
    [⟨⟨175210208731, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9239600827, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨46775479339, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨32851914139, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r100369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 236800864018 417942208512 :=
  path (face J) hinv route12r100369 (by decide +kernel)

/-- Row (2,12), `t = 100520 + 177147z`: buyer `237157117714 + 417942208512z`. -/
def route12r100520 : Chain :=
  ⟨⟨237157117714, 417942208512⟩, 18,
    [⟨⟨46845850411, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨166563023860, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨43868450683, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r100520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237157117714 417942208512 :=
  path (face J) hinv route12r100520 (by decide +kernel)

/-- Row (2,12), `t = 100528 + 177147z`: buyer `237175992082 + 417942208512z`. -/
def route12r100528 : Chain :=
  ⟨⟨237175992082, 417942208512⟩, 18,
    [⟨⟨70274368018, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨87743883979, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨65807912980, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨87743883988, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r100528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237175992082 417942208512 :=
  path (face J) hinv route12r100528 (by decide +kernel)

/-- Row (2,12), `t = 100544 + 177147z`: buyer `237213740818 + 417942208512z`. -/
def route12r100544 : Chain :=
  ⟨⟨237213740818, 417942208512⟩, 18,
    [⟨⟨12340947547, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨118606870450, 208971104256⟩, false, 17, 17⟩,
     ⟨⟨8785694107, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨10969731154, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r100544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237213740818 417942208512 :=
  path (face J) hinv route12r100544 (by decide +kernel)

/-- Row (2,12), `t = 100558 + 177147z`: buyer `237246770962 + 417942208512z`. -/
def route12r100558 : Chain :=
  ⟨⟨237246770962, 417942208512⟩, 18,
    [⟨⟨200176962994, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨98741327419, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨175540137643, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r100558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237246770962 417942208512 :=
  path (face J) hinv route12r100558 (by decide +kernel)

/-- Row (2,12), `t = 100583 + 177147z`: buyer `237305753362 + 417942208512z`. -/
def route12r100583 : Chain :=
  ⟨⟨237305753362, 417942208512⟩, 18,
    [⟨⟨200226729394, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨43895944756, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21947972788, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨46875210580, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨197531751412, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r100583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237305753362 417942208512 :=
  path (face J) hinv route12r100583 (by decide +kernel)

/-- Row (2,12), `t = 100666 + 177147z`: buyer `237501574930 + 417942208512z`. -/
def route12r100666 : Chain :=
  ⟨⟨237501574930, 417942208512⟩, 18,
    [⟨⟨125103710251, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨231935131, 408146688⟩, false, 8, 8⟩,
     ⟨⟨37067765842, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1029660148, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨87864334219, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r100666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237501574930 417942208512 :=
  path (face J) hinv route12r100666 (by decide +kernel)

/-- Row (2,12), `t = 100675 + 177147z`: buyer `237522808594 + 417942208512z`. -/
def route12r100675 : Chain :=
  ⟨⟨237522808594, 417942208512⟩, 18,
    [⟨⟨41704965019, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18535539988, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨43936094836, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r100675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237522808594 417942208512 :=
  path (face J) hinv route12r100675 (by decide +kernel)

/-- Row (2,12), `t = 100757 + 177147z`: buyer `237716270866 + 417942208512z`. -/
def route12r100757 : Chain :=
  ⟨⟨237716270866, 417942208512⟩, 18,
    [⟨⟨83477867410, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2608683355, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨175887523099, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r100757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237716270866 417942208512 :=
  path (face J) hinv route12r100757 (by decide +kernel)

/-- Row (2,12), `t = 100856 + 177147z`: buyer `237949841170 + 417942208512z`. -/
def route12r100856 : Chain :=
  ⟨⟨237949841170, 417942208512⟩, 18,
    [⟨⟨200770178482, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨44015085748, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨386851339, 679477248⟩, false, 23, 23⟩,
     ⟨⟨18568864315, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨198067885876, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r100856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 237949841170 417942208512 :=
  path (face J) hinv route12r100856 (by decide +kernel)

/-- Row (2,12), `t = 100883 + 177147z`: buyer `238013542162 + 417942208512z`. -/
def route12r100883 : Chain :=
  ⟨⟨238013542162, 417942208512⟩, 18,
    [⟨⟨88053737842, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨979479595, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨132080606740, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨88053737851, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r100883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238013542162 417942208512 :=
  path (face J) hinv route12r100883 (by decide +kernel)

/-- Row (2,12), `t = 101030 + 177147z`: buyer `238360358674 + 417942208512z`. -/
def route12r101030 : Chain :=
  ⟨⟨238360358674, 417942208512⟩, 18,
    [⟨⟨176364087067, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r101030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238360358674 417942208512 :=
  path (face J) hinv route12r101030 (by decide +kernel)

/-- Row (2,12), `t = 101161 + 177147z`: buyer `238669426450 + 417942208512z`. -/
def route12r101161 : Chain :=
  ⟨⟨238669426450, 417942208512⟩, 18,
    [⟨⟨44148191986, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨198666863956, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨11037047572, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨88296383476, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨55875055483, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r101161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238669426450 417942208512 :=
  path (face J) hinv route12r101161 (by decide +kernel)

/-- Row (2,12), `t = 101224 + 177147z`: buyer `238818062098 + 417942208512z`. -/
def route12r101224 : Chain :=
  ⟨⟨238818062098, 417942208512⟩, 18,
    [⟨⟨201502739890, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨44175686059, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r101224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238818062098 417942208512 :=
  path (face J) hinv route12r101224 (by decide +kernel)

/-- Row (2,12), `t = 101285 + 177147z`: buyer `238961979154 + 417942208512z`. -/
def route12r101285 : Chain :=
  ⟨⟨238961979154, 417942208512⟩, 18,
    [⟨⟨99455191435, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨176809229236, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r101285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 238961979154 417942208512 :=
  path (face J) hinv route12r101285 (by decide +kernel)

/-- Row (2,12), `t = 101303 + 177147z`: buyer `239004446482 + 417942208512z`. -/
def route12r101303 : Chain :=
  ⟨⟨239004446482, 417942208512⟩, 18,
    [⟨⟨149209299307, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨176840651035, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r101303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239004446482 417942208512 :=
  path (face J) hinv route12r101303 (by decide +kernel)

/-- Row (2,12), `t = 101576 + 177147z`: buyer `239648534290 + 417942208512z`. -/
def route12r101576 : Chain :=
  ⟨⟨239648534290, 417942208512⟩, 18,
    [⟨⟨177317215003, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r101576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239648534290 417942208512 :=
  path (face J) hinv route12r101576 (by decide +kernel)

/-- Row (2,12), `t = 101678 + 177147z`: buyer `239889182482 + 417942208512z`. -/
def route12r101678 : Chain :=
  ⟨⟨239889182482, 417942208512⟩, 18,
    [⟨⟨202406497714, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨149761635634, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨177495271867, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r101678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239889182482 417942208512 :=
  path (face J) hinv route12r101678 (by decide +kernel)

/-- Row (2,12), `t = 101824 + 177147z`: buyer `240233639698 + 417942208512z`. -/
def route12r101824 : Chain :=
  ⟨⟨240233639698, 417942208512⟩, 18,
    [⟨⟨88875068788, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5554691803, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨133312603186, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r101824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240233639698 417942208512 :=
  path (face J) hinv route12r101824 (by decide +kernel)

/-- Row (2,12), `t = 101849 + 177147z`: buyer `240292622098 + 417942208512z`. -/
def route12r101849 : Chain :=
  ⟨⟨240292622098, 417942208512⟩, 18,
    [⟨⟨150013501003, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨5933151163, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨177793778971, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r101849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240292622098 417942208512 :=
  path (face J) hinv route12r101849 (by decide +kernel)

/-- Row (2,12), `t = 101978 + 177147z`: buyer `240596971282 + 417942208512z`. -/
def route12r101978 : Chain :=
  ⟨⟨240596971282, 417942208512⟩, 18,
    [⟨⟨203003694514, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨200271339595, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨22252371067, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r101978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240596971282 417942208512 :=
  path (face J) hinv route12r101978 (by decide +kernel)

/-- Row (2,12), `t = 101980 + 177147z`: buyer `240601689874 + 417942208512z`. -/
def route12r101980 : Chain :=
  ⟨⟨240601689874, 417942208512⟩, 18,
    [⟨⟨133516844884, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨44505614962, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r101980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240601689874 417942208512 :=
  path (face J) hinv route12r101980 (by decide +kernel)

/-- Row (2,12), `t = 102040 + 177147z`: buyer `240743247634 + 417942208512z`. -/
def route12r102040 : Chain :=
  ⟨⟨240743247634, 417942208512⟩, 18,
    [⟨⟨71331332626, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨178127199163, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨56360559115, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨225442236466, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r102040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240743247634 417942208512 :=
  path (face J) hinv route12r102040 (by decide +kernel)

/-- Row (2,12), `t = 102097 + 177147z`: buyer `240877727506 + 417942208512z`. -/
def route12r102097 : Chain :=
  ⟨⟨240877727506, 417942208512⟩, 18,
    [⟨⟨89113350772, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨75189389716, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r102097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240877727506 417942208512 :=
  path (face J) hinv route12r102097 (by decide +kernel)

/-- Row (2,12), `t = 102099 + 177147z`: buyer `240882446098 + 417942208512z`. -/
def route12r102099 : Chain :=
  ⟨⟨240882446098, 417942208512⟩, 18,
    [⟨⟨214117729867, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨178230192859, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r102099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240882446098 417942208512 :=
  path (face J) hinv route12r102099 (by decide +kernel)

/-- Row (2,12), `t = 102202 + 177147z`: buyer `241125453586 + 417942208512z`. -/
def route12r102202 : Chain :=
  ⟨⟨241125453586, 417942208512⟩, 18,
    [⟨⟨71444578834, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨89204997682, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5292191026, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨89204997691, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r102202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241125453586 417942208512 :=
  path (face J) hinv route12r102202 (by decide +kernel)

/-- Row (2,12), `t = 102214 + 177147z`: buyer `241153765138 + 417942208512z`. -/
def route12r102214 : Chain :=
  ⟨⟨241153765138, 417942208512⟩, 18,
    [⟨⟨127027497682, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨50183702731, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨5292812404, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨178430943250, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r102214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241153765138 417942208512 :=
  path (face J) hinv route12r102214 (by decide +kernel)

/-- Row (2,12), `t = 102487 + 177147z`: buyer `241797852946 + 417942208512z`. -/
def route12r102487 : Chain :=
  ⟨⟨241797852946, 417942208512⟩, 18,
    [⟨⟨56607453451, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨178907507218, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r102487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241797852946 417942208512 :=
  path (face J) hinv route12r102487 (by decide +kernel)

/-- Row (2,12), `t = 102571 + 177147z`: buyer `241996033810 + 417942208512z`. -/
def route12r102571 : Chain :=
  ⟨⟨241996033810, 417942208512⟩, 18,
    [⟨⟨47801685691, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨127471161844, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨179054142283, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r102571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 241996033810 417942208512 :=
  path (face J) hinv route12r102571 (by decide +kernel)

/-- Row (2,12), `t = 102748 + 177147z`: buyer `242413629202 + 417942208512z`. -/
def route12r102748 : Chain :=
  ⟨⟨242413629202, 417942208512⟩, 18,
    [⟨⟨95768347339, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨28375806619, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨89681561659, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r102748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 242413629202 417942208512 :=
  path (face J) hinv route12r102748 (by decide +kernel)

/-- Row (2,12), `t = 102844 + 177147z`: buyer `242640121618 + 417942208512z`. -/
def route12r102844 : Chain :=
  ⟨⟨242640121618, 417942208512⟩, 18,
    [⟨⟨204727602610, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨50493011131, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨134648029684, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨179530706251, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r102844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 242640121618 417942208512 :=
  path (face J) hinv route12r102844 (by decide +kernel)

/-- Row (2,12), `t = 102962 + 177147z`: buyer `242918518546 + 417942208512z`. -/
def route12r102962 : Chain :=
  ⟨⟨242918518546, 417942208512⟩, 18,
    [⟨⟨204962500018, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨63978539860, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨89868346804, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r102962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 242918518546 417942208512 :=
  path (face J) hinv route12r102962 (by decide +kernel)

/-- Row (2,12), `t = 102998 + 177147z`: buyer `243003453202 + 417942208512z`. -/
def route12r102998 : Chain :=
  ⟨⟨243003453202, 417942208512⟩, 18,
    [⟨⟨89899768603, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r102998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243003453202 417942208512 :=
  path (face J) hinv route12r102998 (by decide +kernel)

/-- Row (2,12), `t = 103025 + 177147z`: buyer `243067154194 + 417942208512z`. -/
def route12r103025 : Chain :=
  ⟨⟨243067154194, 417942208512⟩, 18,
    [⟨⟨205087911346, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨179846669899, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨83356363, 143327232⟩, true, 16, 16⟩,
     ⟨⟨179846669908, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r103025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243067154194 417942208512 :=
  path (face J) hinv route12r103025 (by decide +kernel)

/-- Row (2,12), `t = 103070 + 177147z`: buyer `243173322514 + 417942208512z`. -/
def route12r103070 : Chain :=
  ⟨⟨243173322514, 417942208512⟩, 18,
    [⟨⟨22490653051, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14232366379, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨12650992363, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨44981306164, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨202415877460, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r103070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243173322514 417942208512 :=
  path (face J) hinv route12r103070 (by decide +kernel)

/-- Row (2,12), `t = 103136 + 177147z`: buyer `243329036050 + 417942208512z`. -/
def route12r103136 : Chain :=
  ⟨⟨243329036050, 417942208512⟩, 18,
    [⟨⟨113931839467, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2813131819, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨90020218834, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r103136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243329036050 417942208512 :=
  path (face J) hinv route12r103136 (by decide +kernel)

/-- Row (2,12), `t = 103150 + 177147z`: buyer `243362066194 + 417942208512z`. -/
def route12r103150 : Chain :=
  ⟨⟨243362066194, 417942208512⟩, 18,
    [⟨⟨64095358996, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨16881082219, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨180064876852, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r103150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243362066194 417942208512 :=
  path (face J) hinv route12r103150 (by decide +kernel)

/-- Row (2,12), `t = 103168 + 177147z`: buyer `243404533522 + 417942208512z`. -/
def route12r103168 : Chain :=
  ⟨⟨243404533522, 417942208512⟩, 18,
    [⟨⟨180096298651, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r103168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243404533522 417942208512 :=
  path (face J) hinv route12r103168 (by decide +kernel)

/-- Row (2,12), `t = 103298 + 177147z`: buyer `243711242002 + 417942208512z`. -/
def route12r103298 : Chain :=
  ⟨⟨243711242002, 417942208512⟩, 18,
    [⟨⟨180323233867, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨180323233876, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r103298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 243711242002 417942208512 :=
  path (face J) hinv route12r103298 (by decide +kernel)

/-- Row (2,12), `t = 103477 + 177147z`: buyer `244133555986 + 417942208512z`. -/
def route12r103477 : Chain :=
  ⟨⟨244133555986, 417942208512⟩, 18,
    [⟨⟨96447824587, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨11289731572, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨45158926555, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨76205688562, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r103477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 244133555986 417942208512 :=
  path (face J) hinv route12r103477 (by decide +kernel)

/-- Row (2,12), `t = 103696 + 177147z`: buyer `244650241810 + 417942208512z`. -/
def route12r103696 : Chain :=
  ⟨⟨244650241810, 417942208512⟩, 18,
    [⟨⟨144977921074, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨90509001940, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨181018004788, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r103696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 244650241810 417942208512 :=
  path (face J) hinv route12r103696 (by decide +kernel)

/-- Row (2,12), `t = 103724 + 177147z`: buyer `244716302098 + 417942208512z`. -/
def route12r103724 : Chain :=
  ⟨⟨244716302098, 417942208512⟩, 18,
    [⟨⟨181066883131, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨755297227, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨229162773979, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r103724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 244716302098 417942208512 :=
  path (face J) hinv route12r103724 (by decide +kernel)

/-- Row (2,12), `t = 103946 + 177147z`: buyer `245240065810 + 417942208512z`. -/
def route12r103946 : Chain :=
  ⟨⟨245240065810, 417942208512⟩, 18,
    [⟨⟨68045406994, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨14549154292, 24794911296⟩, false, 6, 6⟩,
     ⟨⟨57413312146, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨181454418676, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨68045407003, 115964116992⟩, true, 32, 32⟩], 18⟩

theorem row12r103946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245240065810 417942208512 :=
  path (face J) hinv route12r103946 (by decide +kernel)

/-- Row (2,12), `t = 103969 + 177147z`: buyer `245294329618 + 417942208512z`. -/
def route12r103969 : Chain :=
  ⟨⟨245294329618, 417942208512⟩, 18,
    [⟨⟨206967090610, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨181494568747, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨2126889460, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨181494568756, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r103969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245294329618 417942208512 :=
  path (face J) hinv route12r103969 (by decide +kernel)

/-- Row (2,12), `t = 104090 + 177147z`: buyer `245579804434 + 417942208512z`. -/
def route12r104090 : Chain :=
  ⟨⟨245579804434, 417942208512⟩, 18,
    [⟨⟨90852896539, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r104090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245579804434 417942208512 :=
  path (face J) hinv route12r104090 (by decide +kernel)

/-- Row (2,12), `t = 104224 + 177147z`: buyer `245895950098 + 417942208512z`. -/
def route12r104224 : Chain :=
  ⟨⟨245895950098, 417942208512⟩, 18,
    [⟨⟨181939710907, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨45484927732, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨153511631092, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r104224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 245895950098 417942208512 :=
  path (face J) hinv route12r104224 (by decide +kernel)

/-- Row (2,12), `t = 104367 + 177147z`: buyer `246233329426 + 417942208512z`. -/
def route12r104367 : Chain :=
  ⟨⟨246233329426, 417942208512⟩, 18,
    [⟨⟨218874070603, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨22773667348, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨194554732852, 330225942528⟩, false, 24, 24⟩,
     ⟨⟨182189339668, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r104367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246233329426 417942208512 :=
  path (face J) hinv route12r104367 (by decide +kernel)

/-- Row (2,12), `t = 104497 + 177147z`: buyer `246540037906 + 417942208512z`. -/
def route12r104497 : Chain :=
  ⟨⟨246540037906, 417942208512⟩, 18,
    [⟨⟨182416274875, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨760926043, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨43288237108, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r104497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246540037906 417942208512 :=
  path (face J) hinv route12r104497 (by decide +kernel)

/-- Row (2,12), `t = 104500 + 177147z`: buyer `246547115794 + 417942208512z`. -/
def route12r104500 : Chain :=
  ⟨⟨246547115794, 417942208512⟩, 18,
    [⟨⟨45605377963, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨28859653243, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r104500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246547115794 417942208512 :=
  path (face J) hinv route12r104500 (by decide +kernel)

/-- Row (2,12), `t = 104584 + 177147z`: buyer `246745296658 + 417942208512z`. -/
def route12r104584 : Chain :=
  ⟨⟨246745296658, 417942208512⟩, 18,
    [⟨⟨64986415579, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨182568146923, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r104584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 246745296658 417942208512 :=
  path (face J) hinv route12r104584 (by decide +kernel)

/-- Row (2,12), `t = 104783 + 177147z`: buyer `247214796562 + 417942208512z`. -/
def route12r104783 : Chain :=
  ⟨⟨247214796562, 417942208512⟩, 18,
    [⟨⟨24416276203, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨182915532379, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r104783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247214796562 417942208512 :=
  path (face J) hinv route12r104783 (by decide +kernel)

/-- Row (2,12), `t = 104857 + 177147z`: buyer `247389384466 + 417942208512z`. -/
def route12r104857 : Chain :=
  ⟨⟨247389384466, 417942208512⟩, 18,
    [⟨⟨146601116722, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨183044710891, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r104857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247389384466 417942208512 :=
  path (face J) hinv route12r104857 (by decide +kernel)

/-- Row (2,12), `t = 105011 + 177147z`: buyer `247752716050 + 417942208512z`. -/
def route12r105011 : Chain :=
  ⟨⟨247752716050, 417942208512⟩, 18,
    [⟨⟨91656770923, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨34371289099, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨206227734580, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r105011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247752716050 417942208512 :=
  path (face J) hinv route12r105011 (by decide +kernel)

/-- Row (2,12), `t = 105056 + 177147z`: buyer `247858884370 + 417942208512z`. -/
def route12r105056 : Chain :=
  ⟨⟨247858884370, 417942208512⟩, 18,
    [⟨⟨48959779627, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨174079216459, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨183392096347, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r105056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 247858884370 417942208512 :=
  path (face J) hinv route12r105056 (by decide +kernel)

/-- Row (2,12), `t = 105130 + 177147z`: buyer `248033472274 + 417942208512z`. -/
def route12r105130 : Chain :=
  ⟨⟨248033472274, 417942208512⟩, 18,
    [⟨⟨130651376338, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨1612979947, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨183521274859, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r105130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248033472274 417942208512 :=
  path (face J) hinv route12r105130 (by decide +kernel)

/-- Row (2,12), `t = 105296 + 177147z`: buyer `248425115410 + 417942208512z`. -/
def route12r105296 : Chain :=
  ⟨⟨248425115410, 417942208512⟩, 18,
    [⟨⟨87238449298, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨10904806162, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨183811053682, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r105296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248425115410 417942208512 :=
  path (face J) hinv route12r105296 (by decide +kernel)

/-- Row (2,12), `t = 105366 + 177147z`: buyer `248590266130 + 417942208512z`. -/
def route12r105366 : Chain :=
  ⟨⟨248590266130, 417942208512⟩, 18,
    [⟨⟨220969125451, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨10912055572, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨91966624786, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r105366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248590266130 417942208512 :=
  path (face J) hinv route12r105366 (by decide +kernel)

/-- Row (2,12), `t = 105373 + 177147z`: buyer `248606781202 + 417942208512z`. -/
def route12r105373 : Chain :=
  ⟨⟨248606781202, 417942208512⟩, 18,
    [⟨⟨130953366226, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨137959102027, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨91972734580, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r105373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248606781202 417942208512 :=
  path (face J) hinv route12r105373 (by decide +kernel)

/-- Row (2,12), `t = 105380 + 177147z`: buyer `248623296274 + 417942208512z`. -/
def route12r105380 : Chain :=
  ⟨⟨248623296274, 417942208512⟩, 18,
    [⟨⟨49110774571, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨183957688747, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r105380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248623296274 417942208512 :=
  path (face J) hinv route12r105380 (by decide +kernel)

/-- Row (2,12), `t = 105403 + 177147z`: buyer `248677560082 + 417942208512z`. -/
def route12r105403 : Chain :=
  ⟨⟨248677560082, 417942208512⟩, 18,
    [⟨⟨183997838827, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r105403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 248677560082 417942208512 :=
  path (face J) hinv route12r105403 (by decide +kernel)

/-- Row (2,12), `t = 105646 + 177147z`: buyer `249250869010 + 417942208512z`. -/
def route12r105646 : Chain :=
  ⟨⟨249250869010, 417942208512⟩, 18,
    [⟨⟨38901522610, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨92211016564, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r105646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 249250869010 417942208512 :=
  path (face J) hinv route12r105646 (by decide +kernel)

/-- Row (2,12), `t = 105982 + 177147z`: buyer `250043592466 + 417942208512z`. -/
def route12r105982 : Chain :=
  ⟨⟨250043592466, 417942208512⟩, 18,
    [⟨⟨210974281138, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨58537868923, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨185008573387, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1829308402, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨185008573396, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r105982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250043592466 417942208512 :=
  path (face J) hinv route12r105982 (by decide +kernel)

/-- Row (2,12), `t = 106148 + 177147z`: buyer `250435235602 + 417942208512z`. -/
def route12r106148 : Chain :=
  ⟨⟨250435235602, 417942208512⟩, 18,
    [⟨⟨185298352219, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r106148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 250435235602 417942208512 :=
  path (face J) hinv route12r106148 (by decide +kernel)

/-- Row (2,12), `t = 106448 + 177147z`: buyer `251143024402 + 417942208512z`. -/
def route12r106448 : Chain :=
  ⟨⟨251143024402, 417942208512⟩, 18,
    [⟨⟨88192886482, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨7349407156, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨38278162, 63700992⟩, true, 18, 18⟩,
     ⟨⟨92911024468, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨156787353748, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r106448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251143024402 417942208512 :=
  path (face J) hinv route12r106448 (by decide +kernel)

/-- Row (2,12), `t = 106570 + 177147z`: buyer `251430858514 + 417942208512z`. -/
def route12r106570 : Chain :=
  ⟨⟨251430858514, 417942208512⟩, 18,
    [⟨⟨93017509426, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r106570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251430858514 417942208512 :=
  path (face J) hinv route12r106570 (by decide +kernel)

/-- Row (2,12), `t = 106745 + 177147z`: buyer `251843735314 + 417942208512z`. -/
def route12r106745 : Chain :=
  ⟨⟨251843735314, 417942208512⟩, 18,
    [⟨⟨132658428475, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨186340508587, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r106745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251843735314 417942208512 :=
  path (face J) hinv route12r106745 (by decide +kernel)

/-- Row (2,12), `t = 106862 + 177147z`: buyer `252119772946 + 417942208512z`. -/
def route12r106862 : Chain :=
  ⟨⟨252119772946, 417942208512⟩, 18,
    [⟨⟨212726058418, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨26232855508, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨44267943700, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨46636187572, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r106862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252119772946 417942208512 :=
  path (face J) hinv route12r106862 (by decide +kernel)

/-- Row (2,12), `t = 106988 + 177147z`: buyer `252417044242 + 417942208512z`. -/
def route12r106988 : Chain :=
  ⟨⟨252417044242, 417942208512⟩, 18,
    [⟨⟨132960418363, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨11080034875, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨93382351444, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r106988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252417044242 417942208512 :=
  path (face J) hinv route12r106988 (by decide +kernel)

/-- Row (2,12), `t = 107051 + 177147z`: buyer `252565679890 + 417942208512z`. -/
def route12r107051 : Chain :=
  ⟨⟨252565679890, 417942208512⟩, 18,
    [⟨⟨5543279668, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨186874679188, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r107051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252565679890 417942208512 :=
  path (face J) hinv route12r107051 (by decide +kernel)

/-- Row (2,12), `t = 107110 + 177147z`: buyer `252704878354 + 417942208512z`. -/
def route12r107110 : Chain :=
  ⟨⟨252704878354, 417942208512⟩, 18,
    [⟨⟨105174940987, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨13146867604, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨23372209108, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r107110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252704878354 417942208512 :=
  path (face J) hinv route12r107110 (by decide +kernel)

/-- Row (2,12), `t = 107184 + 177147z`: buyer `252879466258 + 417942208512z`. -/
def route12r107184 : Chain :=
  ⟨⟨252879466258, 417942208512⟩, 18,
    [⟨⟨224781747787, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨140330138059, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨118403554420, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨187106851378, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r107184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 252879466258 417942208512 :=
  path (face J) hinv route12r107184 (by decide +kernel)

/-- Row (2,12), `t = 107255 + 177147z`: buyer `253046976274 + 417942208512z`. -/
def route12r107255 : Chain :=
  ⟨⟨253046976274, 417942208512⟩, 18,
    [⟨⟨187230792907, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨46807698196, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨93615396436, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨29620496530, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨177722979220, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r107255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253046976274 417942208512 :=
  path (face J) hinv route12r107255 (by decide +kernel)

/-- Row (2,12), `t = 107324 + 177147z`: buyer `253209767698 + 417942208512z`. -/
def route12r107324 : Chain :=
  ⟨⟨253209767698, 417942208512⟩, 18,
    [⟨⟨11114832052, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨187351243156, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r107324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253209767698 417942208512 :=
  path (face J) hinv route12r107324 (by decide +kernel)

/-- Row (2,12), `t = 107445 + 177147z`: buyer `253495242514 + 417942208512z`. -/
def route12r107445 : Chain :=
  ⟨⟨253495242514, 417942208512⟩, 18,
    [⟨⟨225329104459, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨13187985931, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨93781233163, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨93781233883, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨93781233739, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r107445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253495242514 417942208512 :=
  path (face J) hinv route12r107445 (by decide +kernel)

/-- Row (2,12), `t = 107656 + 177147z`: buyer `253993053970 + 417942208512z`. -/
def route12r107656 : Chain :=
  ⟨⟨253993053970, 417942208512⟩, 18,
    [⟨⟨75257201170, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨26427768859, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨89193719899, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨237849919732, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨783929179, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨46982700244, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23491350100, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r107656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 253993053970 417942208512 :=
  path (face J) hinv route12r107656 (by decide +kernel)

/-- Row (2,12), `t = 107738 + 177147z`: buyer `254186516242 + 417942208512z`. -/
def route12r107738 : Chain :=
  ⟨⟨254186516242, 417942208512⟩, 18,
    [⟨⟨94036972276, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7438471435, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨211583187604, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨141055458418, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r107738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254186516242 417942208512 :=
  path (face J) hinv route12r107738 (by decide +kernel)

/-- Row (2,12), `t = 107740 + 177147z`: buyer `254191234834 + 417942208512z`. -/
def route12r107740 : Chain :=
  ⟨⟨254191234834, 417942208512⟩, 18,
    [⟨⟨211587115348, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨188077435867, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r107740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254191234834 417942208512 :=
  path (face J) hinv route12r107740 (by decide +kernel)

/-- Row (2,12), `t = 107980 + 177147z`: buyer `254757465874 + 417942208512z`. -/
def route12r107980 : Chain :=
  ⟨⟨254757465874, 417942208512⟩, 18,
    [⟨⟨178924310731, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨11781024562, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨786288475, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨47124098299, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r107980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254757465874 417942208512 :=
  path (face J) hinv route12r107980 (by decide +kernel)

/-- Row (2,12), `t = 108050 + 177147z`: buyer `254922616594 + 417942208512z`. -/
def route12r108050 : Chain :=
  ⟨⟨254922616594, 417942208512⟩, 18,
    [⟨⟨50355084754, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨226597881394, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨56649470347, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨79573467250, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨94309294546, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r108050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254922616594 417942208512 :=
  path (face J) hinv route12r108050 (by decide +kernel)

/-- Row (2,12), `t = 108080 + 177147z`: buyer `254993395474 + 417942208512z`. -/
def route12r108080 : Chain :=
  ⟨⟨254993395474, 417942208512⟩, 18,
    [⟨⟨94335479380, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4421975572, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨67158754363, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r108080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 254993395474 417942208512 :=
  path (face J) hinv route12r108080 (by decide +kernel)

/-- Row (2,12), `t = 108416 + 177147z`: buyer `255786118930 + 417942208512z`. -/
def route12r108416 : Chain :=
  ⟨⟨255786118930, 417942208512⟩, 18,
    [⟨⟨44911691659, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨70971562162, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨189257499028, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r108416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 255786118930 417942208512 :=
  path (face J) hinv route12r108416 (by decide +kernel)

/-- Row (2,12), `t = 108514 + 177147z`: buyer `256017329938 + 417942208512z`. -/
def route12r108514 : Chain :=
  ⟨⟨256017329938, 417942208512⟩, 18,
    [⟨⟨213107144923, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨47357143156, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨94714286635, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r108514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256017329938 417942208512 :=
  path (face J) hinv route12r108514 (by decide +kernel)

/-- Row (2,12), `t = 108633 + 177147z`: buyer `256298086162 + 417942208512z`. -/
def route12r108633 : Chain :=
  ⟨⟨256298086162, 417942208512⟩, 18,
    [⟨⟨227820521035, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨35556807412, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨189636306283, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r108633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256298086162 417942208512 :=
  path (face J) hinv route12r108633 (by decide +kernel)

/-- Row (2,12), `t = 108653 + 177147z`: buyer `256345272082 + 417942208512z`. -/
def route12r108653 : Chain :=
  ⟨⟨256345272082, 417942208512⟩, 18,
    [⟨⟨189671219371, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨80017545682, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r108653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256345272082 417942208512 :=
  path (face J) hinv route12r108653 (by decide +kernel)

/-- Row (2,12), `t = 108809 + 177147z`: buyer `256713322258 + 417942208512z`. -/
def route12r108809 : Chain :=
  ⟨⟨256713322258, 417942208512⟩, 18,
    [⟨⟨23742942706, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1669425652, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨67611739195, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r108809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256713322258 417942208512 :=
  path (face J) hinv route12r108809 (by decide +kernel)

/-- Row (2,12), `t = 108876 + 177147z`: buyer `256871395090 + 417942208512z`. -/
def route12r108876 : Chain :=
  ⟨⟨256871395090, 417942208512⟩, 18,
    [⟨⟨228330128971, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨35636343796, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨95030250292, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r108876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256871395090 417942208512 :=
  path (face J) hinv route12r108876 (by decide +kernel)

/-- Row (2,12), `t = 109031 + 177147z`: buyer `257237085970 + 417942208512z`. -/
def route12r109031 : Chain :=
  ⟨⟨257237085970, 417942208512⟩, 18,
    [⟨⟨26765307730, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨190331077195, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r109031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257237085970 417942208512 :=
  path (face J) hinv route12r109031 (by decide +kernel)

/-- Row (2,12), `t = 109049 + 177147z`: buyer `257279553298 + 417942208512z`. -/
def route12r109049 : Chain :=
  ⟨⟨257279553298, 417942208512⟩, 18,
    [⟨⟨120463768882, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨120463768891, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨190362498994, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r109049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257279553298 417942208512 :=
  path (face J) hinv route12r109049 (by decide +kernel)

/-- Row (2,12), `t = 109075 + 177147z`: buyer `257340894994 + 417942208512z`. -/
def route12r109075 : Chain :=
  ⟨⟨257340894994, 417942208512⟩, 18,
    [⟨⟨67777025842, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨47601971506, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨214208871796, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r109075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257340894994 417942208512 :=
  path (face J) hinv route12r109075 (by decide +kernel)

/-- Row (2,12), `t = 109300 + 177147z`: buyer `257871736594 + 417942208512z`. -/
def route12r109300 : Chain :=
  ⟨⟨257871736594, 417942208512⟩, 18,
    [⟨⟨95400329266, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4471890418, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨160988055643, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r109300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257871736594 417942208512 :=
  path (face J) hinv route12r109300 (by decide +kernel)

/-- Row (2,12), `t = 109610 + 177147z`: buyer `258603118354 + 417942208512z`. -/
def route12r109610 : Chain :=
  ⟨⟨258603118354, 417942208512⟩, 18,
    [⟨⟨218196381106, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨102164194900, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨26907442219, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨107629769044, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨191341811764, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r109610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 258603118354 417942208512 :=
  path (face J) hinv route12r109610 (by decide +kernel)

/-- Row (2,12), `t = 109781 + 177147z`: buyer `259006557970 + 417942208512z`. -/
def route12r109781 : Chain :=
  ⟨⟨259006557970, 417942208512⟩, 18,
    [⟨⟨191640318859, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨68215718971, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r109781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259006557970 417942208512 :=
  path (face J) hinv route12r109781 (by decide +kernel)

/-- Row (2,12), `t = 109843 + 177147z`: buyer `259152834322 + 417942208512z`. -/
def route12r109843 : Chain :=
  ⟨⟨259152834322, 417942208512⟩, 18,
    [⟨⟨95874274747, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨95874274738, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨53929279252, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨80893919323, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r109843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259152834322 417942208512 :=
  path (face J) hinv route12r109843 (by decide +kernel)

/-- Row (2,12), `t = 109883 + 177147z`: buyer `259247206162 + 417942208512z`. -/
def route12r109883 : Chain :=
  ⟨⟨259247206162, 417942208512⟩, 18,
    [⟨⟨218739830194, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨191818375723, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨191818375732, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r109883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259247206162 417942208512 :=
  path (face J) hinv route12r109883 (by decide +kernel)

/-- Row (2,12), `t = 110109 + 177147z`: buyer `259780407058 + 417942208512z`. -/
def route12r110109 : Chain :=
  ⟨⟨259780407058, 417942208512⟩, 18,
    [⟨⟨230915917387, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨24026611627, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨144159672754, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨801791380, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨243269443828, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r110109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259780407058 417942208512 :=
  path (face J) hinv route12r110109 (by decide +kernel)

/-- Row (2,12), `t = 110156 + 177147z`: buyer `259891293970 + 417942208512z`. -/
def route12r110156 : Chain :=
  ⟨⟨259891293970, 417942208512⟩, 18,
    [⟨⟨40562213842, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨68448735892, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨192294939700, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r110156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259891293970 417942208512 :=
  path (face J) hinv route12r110156 (by decide +kernel)

/-- Row (2,12), `t = 110174 + 177147z`: buyer `259933761298 + 417942208512z`. -/
def route12r110174 : Chain :=
  ⟨⟨259933761298, 417942208512⟩, 18,
    [⟨⟨192326361499, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r110174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259933761298 417942208512 :=
  path (face J) hinv route12r110174 (by decide +kernel)

/-- Row (2,12), `t = 110188 + 177147z`: buyer `259966791442 + 417942208512z`. -/
def route12r110188 : Chain :=
  ⟨⟨259966791442, 417942208512⟩, 18,
    [⟨⟨45645746644, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨12021925042, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨96175400338, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r110188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259966791442 417942208512 :=
  path (face J) hinv route12r110188 (by decide +kernel)

/-- Row (2,12), `t = 110266 + 177147z`: buyer `260150816530 + 417942208512z`. -/
def route12r110266 : Chain :=
  ⟨⟨260150816530, 417942208512⟩, 18,
    [⟨⟨51387815611, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨108273916018, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨192486961810, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r110266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260150816530 417942208512 :=
  path (face J) hinv route12r110266 (by decide +kernel)

/-- Row (2,12), `t = 110305 + 177147z`: buyer `260242829074 + 417942208512z`. -/
def route12r110305 : Chain :=
  ⟨⟨260242829074, 417942208512⟩, 18,
    [⟨⟨182776856635, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨162468316594, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨48138760594, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r110305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260242829074 417942208512 :=
  path (face J) hinv route12r110305 (by decide +kernel)

/-- Row (2,12), `t = 110414 + 177147z`: buyer `260499992338 + 417942208512z`. -/
def route12r110414 : Chain :=
  ⟨⟨260499992338, 417942208512⟩, 18,
    [⟨⟨48186329707, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨40657215691, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨45739367668, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨108419241844, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r110414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260499992338 417942208512 :=
  path (face J) hinv route12r110414 (by decide +kernel)

/-- Row (2,12), `t = 110539 + 177147z`: buyer `260794904338 + 417942208512z`. -/
def route12r110539 : Chain :=
  ⟨⟨260794904338, 417942208512⟩, 18,
    [⟨⟨108541983250, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨192963525778, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r110539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260794904338 417942208512 :=
  path (face J) hinv route12r110539 (by decide +kernel)

/-- Row (2,12), `t = 110734 + 177147z`: buyer `261254967058 + 417942208512z`. -/
def route12r110734 : Chain :=
  ⟨⟨261254967058, 417942208512⟩, 18,
    [⟨⟨36244486612, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨7645321396, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨96651964306, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r110734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261254967058 417942208512 :=
  path (face J) hinv route12r110734 (by decide +kernel)

/-- Row (2,12), `t = 110812 + 177147z`: buyer `261438992146 + 417942208512z`. -/
def route12r110812 : Chain :=
  ⟨⟨261438992146, 417942208512⟩, 18,
    [⟨⟨220589149618, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨72540033652, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨193440089746, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r110812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261438992146 417942208512 :=
  path (face J) hinv route12r110812 (by decide +kernel)

/-- Row (2,12), `t = 110837 + 177147z`: buyer `261497974546 + 417942208512z`. -/
def route12r110837 : Chain :=
  ⟨⟨261497974546, 417942208512⟩, 18,
    [⟨⟨24185466388, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨61219461844, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨29055330523, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨244877847220, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r110837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261497974546 417942208512 :=
  path (face J) hinv route12r110837 (by decide +kernel)

/-- Row (2,12), `t = 110872 + 177147z`: buyer `261580549906 + 417942208512z`. -/
def route12r110872 : Chain :=
  ⟨⟨261580549906, 417942208512⟩, 18,
    [⟨⟨137787285547, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨145158621076, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨12096551755, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨193544829172, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨108868966354, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r110872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261580549906 417942208512 :=
  path (face J) hinv route12r110872 (by decide +kernel)

/-- Row (2,12), `t = 110896 + 177147z`: buyer `261637173010 + 417942208512z`. -/
def route12r110896 : Chain :=
  ⟨⟨261637173010, 417942208512⟩, 18,
    [⟨⟨163338799060, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨193586724811, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r110896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261637173010 417942208512 :=
  path (face J) hinv route12r110896 (by decide +kernel)

/-- Row (2,12), `t = 110957 + 177147z`: buyer `261781090066 + 417942208512z`. -/
def route12r110957 : Chain :=
  ⟨⟨261781090066, 417942208512⟩, 18,
    [⟨⟨193693209778, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨81714322900, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨61285742164, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r110957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261781090066 417942208512 :=
  path (face J) hinv route12r110957 (by decide +kernel)

/-- Row (2,12), `t = 110968 + 177147z`: buyer `261807042322 + 417942208512z`. -/
def route12r110968 : Chain :=
  ⟨⟨261807042322, 417942208512⟩, 18,
    [⟨⟨103429942642, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨96856205707, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨193712412052, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨145284309010, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r110968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261807042322 417942208512 :=
  path (face J) hinv route12r110968 (by decide +kernel)

/-- Row (2,12), `t = 111046 + 177147z`: buyer `261991067410 + 417942208512z`. -/
def route12r111046 : Chain :=
  ⟨⟨261991067410, 417942208512⟩, 18,
    [⟨⟨221054963122, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨48462143284, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1135831483, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨72693214930, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r111046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 261991067410 417942208512 :=
  path (face J) hinv route12r111046 (by decide +kernel)

/-- Row (2,12), `t = 111050 + 177147z`: buyer `262000504594 + 417942208512z`. -/
def route12r111050 : Chain :=
  ⟨⟨262000504594, 417942208512⟩, 18,
    [⟨⟨51753186091, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨20445703147, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨96927777883, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r111050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262000504594 417942208512 :=
  path (face J) hinv route12r111050 (by decide +kernel)

/-- Row (2,12), `t = 111085 + 177147z`: buyer `262083079954 + 417942208512z`. -/
def route12r111085 : Chain :=
  ⟨⟨262083079954, 417942208512⟩, 18,
    [⟨⟨122712882418, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨232962737716, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨8628249547, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨24239581714, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r111085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262083079954 417942208512 :=
  path (face J) hinv route12r111085 (by decide +kernel)

/-- Row (2,12), `t = 111241 + 177147z`: buyer `262451130130 + 417942208512z`. -/
def route12r111241 : Chain :=
  ⟨⟨262451130130, 417942208512⟩, 18,
    [⟨⟨97094487988, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨18205216498, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r111241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262451130130 417942208512 :=
  path (face J) hinv route12r111241 (by decide +kernel)

/-- Row (2,12), `t = 111267 + 177147z`: buyer `262512471826 + 417942208512z`. -/
def route12r111267 : Chain :=
  ⟨⟨262512471826, 417942208512⟩, 18,
    [⟨⟨221494898098, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨72837886132, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨97117181515, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨109256829202, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r111267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262512471826 417942208512 :=
  path (face J) hinv route12r111267 (by decide +kernel)

/-- Row (2,12), `t = 111317 + 177147z`: buyer `262630436626 + 417942208512z`. -/
def route12r111317 : Chain :=
  ⟨⟨262630436626, 417942208512⟩, 18,
    [⟨⟨124646867380, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨69170156146, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨194321645803, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r111317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262630436626 417942208512 :=
  path (face J) hinv route12r111317 (by decide +kernel)

/-- Row (2,12), `t = 111322 + 177147z`: buyer `262642233106 + 417942208512z`. -/
def route12r111322 : Chain :=
  ⟨⟨262642233106, 417942208512⟩, 18,
    [⟨⟨194330374075, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨163966253131, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r111322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262642233106 417942208512 :=
  path (face J) hinv route12r111322 (by decide +kernel)

/-- Row (2,12), `t = 111461 + 177147z`: buyer `262970175250 + 417942208512z`. -/
def route12r111461 : Chain :=
  ⟨⟨262970175250, 417942208512⟩, 18,
    [⟨⟨221881085362, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨97286510098, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9120610315, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨109447323931, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨123128239348, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r111461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 262970175250 417942208512 :=
  path (face J) hinv route12r111461 (by decide +kernel)

/-- Row (2,12), `t = 111560 + 177147z`: buyer `263203745554 + 417942208512z`. -/
def route12r111560 : Chain :=
  ⟨⟨263203745554, 417942208512⟩, 18,
    [⟨⟨17330287771, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨58489721227, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨109544535028, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨82158401332, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨97372920052, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r111560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 263203745554 417942208512 :=
  path (face J) hinv route12r111560 (by decide +kernel)

/-- Row (2,12), `t = 111619 + 177147z`: buyer `263342944018 + 417942208512z`. -/
def route12r111619 : Chain :=
  ⟨⟨263342944018, 417942208512⟩, 18,
    [⟨⟨23119270804, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨97424416882, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨97424416891, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r111619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 263342944018 417942208512 :=
  path (face J) hinv route12r111619 (by decide +kernel)

/-- Row (2,12), `t = 111803 + 177147z`: buyer `263777054482 + 417942208512z`. -/
def route12r111803 : Chain :=
  ⟨⟨263777054482, 417942208512⟩, 18,
    [⟨⟨5146084891, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨97585017202, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r111803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 263777054482 417942208512 :=
  path (face J) hinv route12r111803 (by decide +kernel)

/-- Row (2,12), `t = 111892 + 177147z`: buyer `263987031826 + 417942208512z`. -/
def route12r111892 : Chain :=
  ⟨⟨263987031826, 417942208512⟩, 18,
    [⟨⟨247208706523, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨6866908507, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨97662698875, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r111892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 263987031826 417942208512 :=
  path (face J) hinv route12r111892 (by decide +kernel)

/-- Row (2,12), `t = 112075 + 177147z`: buyer `264418782994 + 417942208512z`. -/
def route12r112075 : Chain :=
  ⟨⟨264418782994, 417942208512⟩, 18,
    [⟨⟨48911213170, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨146733639499, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨61903254187, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨48911213179, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r112075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 264418782994 417942208512 :=
  path (face J) hinv route12r112075 (by decide +kernel)

/-- Row (2,12), `t = 112076 + 177147z`: buyer `264421142290 + 417942208512z`. -/
def route12r112076 : Chain :=
  ⟨⟨264421142290, 417942208512⟩, 18,
    [⟨⟨24455824795, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨123807613042, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨97823299186, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r112076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 264421142290 417942208512 :=
  path (face J) hinv route12r112076 (by decide +kernel)

/-- Row (2,12), `t = 112312 + 177147z`: buyer `264977936146 + 417942208512z`. -/
def route12r112312 : Chain :=
  ⟨⟨264977936146, 417942208512⟩, 18,
    [⟨⟨196058573083, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r112312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 264977936146 417942208512 :=
  path (face J) hinv route12r112312 (by decide +kernel)

/-- Row (2,12), `t = 112348 + 177147z`: buyer `265062870802 + 417942208512z`. -/
def route12r112348 : Chain :=
  ⟨⟨265062870802, 417942208512⟩, 18,
    [⟨⟨23270265748, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨147091062484, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨49030354171, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r112348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 265062870802 417942208512 :=
  path (face J) hinv route12r112348 (by decide +kernel)

/-- Row (2,12), `t = 112460 + 177147z`: buyer `265327111954 + 417942208512z`. -/
def route12r112460 : Chain :=
  ⟨⟨265327111954, 417942208512⟩, 18,
    [⟨⟨223869750706, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨55967437675, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨196316930098, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨196316930107, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r112460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 265327111954 417942208512 :=
  path (face J) hinv route12r112460 (by decide +kernel)

/-- Row (2,12), `t = 112645 + 177147z`: buyer `265763581714 + 417942208512z`. -/
def route12r112645 : Chain :=
  ⟨⟨265763581714, 417942208512⟩, 18,
    [⟨⟨36869976820, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨12289992274, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r112645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 265763581714 417942208512 :=
  path (face J) hinv route12r112645 (by decide +kernel)

/-- Row (2,12), `t = 113188 + 177147z`: buyer `267044679442 + 417942208512z`. -/
def route12r113188 : Chain :=
  ⟨⟨267044679442, 417942208512⟩, 18,
    [⟨⟨98793883675, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5209833691, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨93777006772, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r113188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267044679442 417942208512 :=
  path (face J) hinv route12r113188 (by decide +kernel)

/-- Row (2,12), `t = 113404 + 177147z`: buyer `267554287378 + 417942208512z`. -/
def route12r113404 : Chain :=
  ⟨⟨267554287378, 417942208512⟩, 18,
    [⟨⟨197964828955, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r113404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267554287378 417942208512 :=
  path (face J) hinv route12r113404 (by decide +kernel)

/-- Row (2,12), `t = 113503 + 177147z`: buyer `267787857682 + 417942208512z`. -/
def route12r113503 : Chain :=
  ⟨⟨267787857682, 417942208512⟩, 18,
    [⟨⟨225946004914, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨49534412212, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3482888347, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨41794660306, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨222904854964, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r113503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267787857682 417942208512 :=
  path (face J) hinv route12r113503 (by decide +kernel)

/-- Row (2,12), `t = 113533 + 177147z`: buyer `267858636562 + 417942208512z`. -/
def route12r113533 : Chain :=
  ⟨⟨267858636562, 417942208512⟩, 18,
    [⟨⟨141094261234, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨250834242196, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨24773752315, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r113533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267858636562 417942208512 :=
  path (face J) hinv route12r113533 (by decide +kernel)

/-- Row (2,12), `t = 113652 + 177147z`: buyer `268139392786 + 417942208512z`. -/
def route12r113652 : Chain :=
  ⟨⟨268139392786, 417942208512⟩, 18,
    [⟨⟨99198875764, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨99198875476, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨188322865714, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r113652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 268139392786 417942208512 :=
  path (face J) hinv route12r113652 (by decide +kernel)

/-- Row (2,12), `t = 113941 + 177147z`: buyer `268821229330 + 417942208512z`. -/
def route12r113941 : Chain :=
  ⟨⟨268821229330, 417942208512⟩, 18,
    [⟨⟨125867827540, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨99451122994, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r113941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 268821229330 417942208512 :=
  path (face J) hinv route12r113941 (by decide +kernel)

/-- Row (2,12), `t = 114079 + 177147z`: buyer `269146812178 + 417942208512z`. -/
def route12r114079 : Chain :=
  ⟨⟨269146812178, 417942208512⟩, 18,
    [⟨⟨224036039755, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨24892893307, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r114079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269146812178 417942208512 :=
  path (face J) hinv route12r114079 (by decide +kernel)

/-- Row (2,12), `t = 114116 + 177147z`: buyer `269234106130 + 417942208512z`. -/
def route12r114116 : Chain :=
  ⟨⟨269234106130, 417942208512⟩, 18,
    [⟨⟨112054351339, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨778155211, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨328284235, 509607936⟩, false, 21, 21⟩,
     ⟨⟨24900966964, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r114116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269234106130 417942208512 :=
  path (face J) hinv route12r114116 (by decide +kernel)

/-- Row (2,12), `t = 114205 + 177147z`: buyer `269444083474 + 417942208512z`. -/
def route12r114205 : Chain :=
  ⟨⟨269444083474, 417942208512⟩, 18,
    [⟨⟨199363099060, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨112141743220, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r114205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269444083474 417942208512 :=
  path (face J) hinv route12r114205 (by decide +kernel)

/-- Row (2,12), `t = 114381 + 177147z`: buyer `269859319570 + 417942208512z`. -/
def route12r114381 : Chain :=
  ⟨⟨269859319570, 417942208512⟩, 18,
    [⟨⟨227693800882, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨199670334427, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3948558859, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨47382706315, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨189530825266, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r114381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269859319570 417942208512 :=
  path (face J) hinv route12r114381 (by decide +kernel)

/-- Row (2,12), `t = 114487 + 177147z`: buyer `270109404946 + 417942208512z`. -/
def route12r114487 : Chain :=
  ⟨⟨270109404946, 417942208512⟩, 18,
    [⟨⟨94853234107, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨10539248203, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨99927686962, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r114487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270109404946 417942208512 :=
  path (face J) hinv route12r114487 (by decide +kernel)

/-- Row (2,12), `t = 114514 + 177147z`: buyer `270173105938 + 417942208512z`. -/
def route12r114514 : Chain :=
  ⟨⟨270173105938, 417942208512⟩, 18,
    [⟨⟨80051290642, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨168667739947, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨74963440018, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨99951253012, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨253001609947, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r114514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270173105938 417942208512 :=
  path (face J) hinv route12r114514 (by decide +kernel)

/-- Row (2,12), `t = 114553 + 177147z`: buyer `270265118482 + 417942208512z`. -/
def route12r114553 : Chain :=
  ⟨⟨270265118482, 417942208512⟩, 18,
    [⟨⟨228036193714, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨35590468276, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨494312059, 764411904⟩, false, 20, 20⟩,
     ⟨⟨99985293595, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r114553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270265118482 417942208512 :=
  path (face J) hinv route12r114553 (by decide +kernel)

/-- Row (2,12), `t = 114580 + 177147z`: buyer `270328819474 + 417942208512z`. -/
def route12r114580 : Chain :=
  ⟨⟨270328819474, 417942208512⟩, 18,
    [⟨⟨225019934875, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨1318476178, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨200017719892, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r114580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270328819474 417942208512 :=
  path (face J) hinv route12r114580 (by decide +kernel)

/-- Row (2,12), `t = 114659 + 177147z`: buyer `270515203858 + 417942208512z`. -/
def route12r114659 : Chain :=
  ⟨⟨270515203858, 417942208512⟩, 18,
    [⟨⟨200155626676, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨742154194, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨253321965019, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r114659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270515203858 417942208512 :=
  path (face J) hinv route12r114659 (by decide +kernel)

/-- Row (2,12), `t = 114667 + 177147z`: buyer `270534078226 + 417942208512z`. -/
def route12r114667 : Chain :=
  ⟨⟨270534078226, 417942208512⟩, 18,
    [⟨⟨200169591922, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨47501182459, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r114667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270534078226 417942208512 :=
  path (face J) hinv route12r114667 (by decide +kernel)

/-- Row (2,12), `t = 114790 + 177147z`: buyer `270824271634 + 417942208512z`. -/
def route12r114790 : Chain :=
  ⟨⟨270824271634, 417942208512⟩, 18,
    [⟨⟨100192153771, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15850711828, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨100192153780, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r114790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270824271634 417942208512 :=
  path (face J) hinv route12r114790 (by decide +kernel)

/-- Row (2,12), `t = 114853 + 177147z`: buyer `270972907282 + 417942208512z`. -/
def route12r114853 : Chain :=
  ⟨⟨270972907282, 417942208512⟩, 18,
    [⟨⟨200494283851, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨100247141908, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨1672672267, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨200494283860, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r114853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 270972907282 417942208512 :=
  path (face J) hinv route12r114853 (by decide +kernel)

/-- Row (2,12), `t = 114940 + 177147z`: buyer `271178166034 + 417942208512z`. -/
def route12r114940 : Chain :=
  ⟨⟨271178166034, 417942208512⟩, 18,
    [⟨⟨228806577586, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨50161538971, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨31742848882, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨169295194036, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r114940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271178166034 417942208512 :=
  path (face J) hinv route12r114940 (by decide +kernel)

/-- Row (2,12), `t = 115063 + 177147z`: buyer `271468359442 + 417942208512z`. -/
def route12r115063 : Chain :=
  ⟨⟨271468359442, 417942208512⟩, 18,
    [⟨⟨160870138930, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨104733163, 161243136⟩, true, 13, 13⟩,
     ⟨⟨100430435764, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r115063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271468359442 417942208512 :=
  path (face J) hinv route12r115063 (by decide +kernel)

/-- Row (2,12), `t = 115070 + 177147z`: buyer `271484874514 + 417942208512z`. -/
def route12r115070 : Chain :=
  ⟨⟨271484874514, 417942208512⟩, 18,
    [⟨⟨26813320939, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨107253283762, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨200873091115, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r115070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271484874514 417942208512 :=
  path (face J) hinv route12r115070 (by decide +kernel)

/-- Row (2,12), `t = 115126 + 177147z`: buyer `271616995090 + 417942208512z`. -/
def route12r115126 : Chain :=
  ⟨⟨271616995090, 417942208512⟩, 18,
    [⟨⟨229176839602, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨200970847819, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨200970847828, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r115126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271616995090 417942208512 :=
  path (face J) hinv route12r115126 (by decide +kernel)

/-- Row (2,12), `t = 115211 + 177147z`: buyer `271817535250 + 417942208512z`. -/
def route12r115211 : Chain :=
  ⟨⟨271817535250, 417942208512⟩, 18,
    [⟨⟨100559614267, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨52433938, 80621568⟩, false, 12, 12⟩,
     ⟨⟨23863267828, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨254541523636, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r115211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271817535250 417942208512 :=
  path (face J) hinv route12r115211 (by decide +kernel)

/-- Row (2,12), `t = 115237 + 177147z`: buyer `271878876946 + 417942208512z`. -/
def route12r115237 : Chain :=
  ⟨⟨271878876946, 417942208512⟩, 18,
    [⟨⟨127299483307, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨100582307794, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r115237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 271878876946 417942208512 :=
  path (face J) hinv route12r115237 (by decide +kernel)

/-- Row (2,12), `t = 115313 + 177147z`: buyer `272058183442 + 417942208512z`. -/
def route12r115313 : Chain :=
  ⟨⟨272058183442, 417942208512⟩, 18,
    [⟨⟨63691719211, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨201297285451, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨100648642708, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r115313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272058183442 417942208512 :=
  path (face J) hinv route12r115313 (by decide +kernel)

/-- Row (2,12), `t = 115343 + 177147z`: buyer `272128962322 + 417942208512z`. -/
def route12r115343 : Chain :=
  ⟨⟨272128962322, 417942208512⟩, 18,
    [⟨⟨11945304244, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨201349655083, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r115343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272128962322 417942208512 :=
  path (face J) hinv route12r115343 (by decide +kernel)

/-- Row (2,12), `t = 115417 + 177147z`: buyer `272303550226 + 417942208512z`. -/
def route12r115417 : Chain :=
  ⟨⟨272303550226, 417942208512⟩, 18,
    [⟨⟨71717807467, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨201478833595, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r115417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272303550226 417942208512 :=
  path (face J) hinv route12r115417 (by decide +kernel)

/-- Row (2,12), `t = 115586 + 177147z`: buyer `272702271250 + 417942208512z`. -/
def route12r115586 : Chain :=
  ⟨⟨272702271250, 417942208512⟩, 18,
    [⟨⟨7093611892, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨100886924692, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r115586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272702271250 417942208512 :=
  path (face J) hinv route12r115586 (by decide +kernel)

/-- Row (2,12), `t = 115609 + 177147z`: buyer `272756535058 + 417942208512z`. -/
def route12r115609 : Chain :=
  ⟨⟨272756535058, 417942208512⟩, 18,
    [⟨⟨63855210763, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨56760187339, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨100906999732, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r115609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272756535058 417942208512 :=
  path (face J) hinv route12r115609 (by decide +kernel)

/-- Row (2,12), `t = 115797 + 177147z`: buyer `273200082706 + 417942208512z`. -/
def route12r115797 : Chain :=
  ⟨⟨273200082706, 417942208512⟩, 18,
    [⟨⟨242844517963, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨75803318587, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨17988482836, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨202142182708, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r115797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273200082706 417942208512 :=
  path (face J) hinv route12r115797 (by decide +kernel)

/-- Row (2,12), `t = 115815 + 177147z`: buyer `273242550034 + 417942208512z`. -/
def route12r115815 : Chain :=
  ⟨⟨273242550034, 417942208512⟩, 18,
    [⟨⟨242882266699, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨202173604507, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r115815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273242550034 417942208512 :=
  path (face J) hinv route12r115815 (by decide +kernel)

/-- Row (2,12), `t = 116183 + 177147z`: buyer `274110770962 + 417942208512z`. -/
def route12r116183 : Chain :=
  ⟨⟨274110770962, 417942208512⟩, 18,
    [⟨⟨64172251819, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨202816005643, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨256689007282, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r116183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 274110770962 417942208512 :=
  path (face J) hinv route12r116183 (by decide +kernel)

/-- Row (2,12), `t = 116593 + 177147z`: buyer `275078082322 + 417942208512z`. -/
def route12r116593 : Chain :=
  ⟨⟨275078082322, 417942208512⟩, 18,
    [⟨⟨72448548427, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨9540549586, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨108672822676, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨203531724532, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r116593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275078082322 417942208512 :=
  path (face J) hinv route12r116593 (by decide +kernel)

/-- Row (2,12), `t = 116648 + 177147z`: buyer `275207843602 + 417942208512z`. -/
def route12r116648 : Chain :=
  ⟨⟨275207843602, 417942208512⟩, 18,
    [⟨⟨72482724235, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨101813867794, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r116648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275207843602 417942208512 :=
  path (face J) hinv route12r116648 (by decide +kernel)

/-- Row (2,12), `t = 116668 + 177147z`: buyer `275255029522 + 417942208512z`. -/
def route12r116668 : Chain :=
  ⟨⟨275255029522, 417942208512⟩, 18,
    [⟨⟨101831324347, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r116668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275255029522 417942208512 :=
  path (face J) hinv route12r116668 (by decide +kernel)

/-- Row (2,12), `t = 116701 + 177147z`: buyer `275332886290 + 417942208512z`. -/
def route12r116701 : Chain :=
  ⟨⟨275332886290, 417942208512⟩, 18,
    [⟨⟨101860127659, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4028647627, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨114592643659, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨257833448155, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r116701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275332886290 417942208512 :=
  path (face J) hinv route12r116701 (by decide +kernel)

/-- Row (2,12), `t = 116726 + 177147z`: buyer `275391868690 + 417942208512z`. -/
def route12r116726 : Chain :=
  ⟨⟨275391868690, 417942208512⟩, 18,
    [⟨⟨193416511339, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨895446811, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨203763896722, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r116726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275391868690 417942208512 :=
  path (face J) hinv route12r116726 (by decide +kernel)

/-- Row (2,12), `t = 116828 + 177147z`: buyer `275632516882 + 417942208512z`. -/
def route12r116828 : Chain :=
  ⟨⟨275632516882, 417942208512⟩, 18,
    [⟨⟨203941953586, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨61251670450, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨3402870571, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨72594572347, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r116828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275632516882 417942208512 :=
  path (face J) hinv route12r116828 (by decide +kernel)

/-- Row (2,12), `t = 116854 + 177147z`: buyer `275693858578 + 417942208512z`. -/
def route12r116854 : Chain :=
  ⟨⟨275693858578, 417942208512⟩, 18,
    [⟨⟨57371439547, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨50996835154, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨48407152123, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r116854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275693858578 417942208512 :=
  path (face J) hinv route12r116854 (by decide +kernel)

/-- Row (2,12), `t = 116921 + 177147z`: buyer `275851931410 + 417942208512z`. -/
def route12r116921 : Chain :=
  ⟨⟨275851931410, 417942208512⟩, 18,
    [⟨⟨129159752050, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨32289938011, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨81733905586, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨193739628052, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨102052149778, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r116921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 275851931410 417942208512 :=
  path (face J) hinv route12r116921 (by decide +kernel)

/-- Row (2,12), `t = 117124 + 177147z`: buyer `276330868498 + 417942208512z`. -/
def route12r117124 : Chain :=
  ⟨⟨276330868498, 417942208512⟩, 18,
    [⟨⟨109167750514, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨51114666907, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨204458667634, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r117124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276330868498 417942208512 :=
  path (face J) hinv route12r117124 (by decide +kernel)

/-- Row (2,12), `t = 117139 + 177147z`: buyer `276366257938 + 417942208512z`. -/
def route12r117139 : Chain :=
  ⟨⟨276366257938, 417942208512⟩, 18,
    [⟨⟨145575642034, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨57511364788, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨115022731060, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨204484852468, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r117139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276366257938 417942208512 :=
  path (face J) hinv route12r117139 (by decide +kernel)

/-- Row (2,12), `t = 117214 + 177147z`: buyer `276543205138 + 417942208512z`. -/
def route12r117214 : Chain :=
  ⟨⟨276543205138, 417942208512⟩, 18,
    [⟨⟨233333329330, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨129483421147, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨5395142548, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨38365457995, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨102307888315, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r117214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276543205138 417942208512 :=
  path (face J) hinv route12r117214 (by decide +kernel)

/-- Row (2,12), `t = 117260 + 177147z`: buyer `276651732754 + 417942208512z`. -/
def route12r117260 : Chain :=
  ⟨⟨276651732754, 417942208512⟩, 18,
    [⟨⟨102348038395, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r117260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276651732754 417942208512 :=
  path (face J) hinv route12r117260 (by decide +kernel)

/-- Row (2,12), `t = 117356 + 177147z`: buyer `276878225170 + 417942208512z`. -/
def route12r117356 : Chain :=
  ⟨⟨276878225170, 417942208512⟩, 18,
    [⟨⟨129640284667, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨204863659723, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r117356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276878225170 417942208512 :=
  path (face J) hinv route12r117356 (by decide +kernel)

/-- Row (2,12), `t = 117397 + 177147z`: buyer `276974956306 + 417942208512z`. -/
def route12r117397 : Chain :=
  ⟨⟨276974956306, 417942208512⟩, 18,
    [⟨⟨51233807899, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r117397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 276974956306 417942208512 :=
  path (face J) hinv route12r117397 (by decide +kernel)

/-- Row (2,12), `t = 117412 + 177147z`: buyer `277010345746 + 417942208512z`. -/
def route12r117412 : Chain :=
  ⟨⟨277010345746, 417942208512⟩, 18,
    [⟨⟨36478728658, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨41038569748, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨204961416436, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r117412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277010345746 417942208512 :=
  path (face J) hinv route12r117412 (by decide +kernel)

/-- Row (2,12), `t = 117430 + 177147z`: buyer `277052813074 + 417942208512z`. -/
def route12r117430 : Chain :=
  ⟨⟨277052813074, 417942208512⟩, 18,
    [⟨⟨129722030443, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨51248209330, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨64861015339, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨28827117874, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨204992838235, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r117430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277052813074 417942208512 :=
  path (face J) hinv route12r117430 (by decide +kernel)

/-- Row (2,12), `t = 117670 + 177147z`: buyer `277619044114 + 417942208512z`. -/
def route12r117670 : Chain :=
  ⟨⟨277619044114, 417942208512⟩, 18,
    [⟨⟨173316202507, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨205411795570, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r117670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277619044114 417942208512 :=
  path (face J) hinv route12r117670 (by decide +kernel)

/-- Row (2,12), `t = 117703 + 177147z`: buyer `277696900882 + 417942208512z`. -/
def route12r117703 : Chain :=
  ⟨⟨277696900882, 417942208512⟩, 18,
    [⟨⟨205469402203, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨173364808114, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨43341202027, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r117703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277696900882 417942208512 :=
  path (face J) hinv route12r117703 (by decide +kernel)

/-- Row (2,12), `t = 117747 + 177147z`: buyer `277800709906 + 417942208512z`. -/
def route12r117747 : Chain :=
  ⟨⟨277800709906, 417942208512⟩, 18,
    [⟨⟨195108317515, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨19269957268, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨102773105524, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r117747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277800709906 417942208512 :=
  path (face J) hinv route12r117747 (by decide +kernel)

/-- Row (2,12), `t = 117800 + 177147z`: buyer `277925752594 + 417942208512z`. -/
def route12r117800 : Chain :=
  ⟨⟨277925752594, 417942208512⟩, 18,
    [⟨⟨205638730804, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨80418331, 120932352⟩, false, 11, 11⟩,
     ⟨⟨73198552123, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r117800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 277925752594 417942208512 :=
  path (face J) hinv route12r117800 (by decide +kernel)

/-- Row (2,12), `t = 117910 + 177147z`: buyer `278185275154 + 417942208512z`. -/
def route12r117910 : Chain :=
  ⟨⟨278185275154, 417942208512⟩, 18,
    [⟨⟨234718825906, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨260504546635, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨38593265995, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨205830752914, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨28944949627, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r117910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278185275154 417942208512 :=
  path (face J) hinv route12r117910 (by decide +kernel)

/-- Row (2,12), `t = 117931 + 177147z`: buyer `278234820370 + 417942208512z`. -/
def route12r117931 : Chain :=
  ⟨⟨278234820370, 417942208512⟩, 18,
    [⟨⟨86850314299, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨102933705835, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r117931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278234820370 417942208512 :=
  path (face J) hinv route12r117931 (by decide +kernel)

/-- Row (2,12), `t = 118027 + 177147z`: buyer `278461312786 + 417942208512z`. -/
def route12r118027 : Chain :=
  ⟨⟨278461312786, 417942208512⟩, 18,
    [⟨⟨25754374324, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28973671435, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨206034994603, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r118027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278461312786 417942208512 :=
  path (face J) hinv route12r118027 (by decide +kernel)

/-- Row (2,12), `t = 118083 + 177147z`: buyer `278593433362 + 417942208512z`. -/
def route12r118083 : Chain :=
  ⟨⟨278593433362, 417942208512⟩, 18,
    [⟨⟨247638607435, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨260886763252, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨3869353243, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨206132751316, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r118083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 278593433362 417942208512 :=
  path (face J) hinv route12r118083 (by decide +kernel)

/-- Row (2,12), `t = 118270 + 177147z`: buyer `279034621714 + 417942208512z`. -/
def route12r118270 : Chain :=
  ⟨⟨279034621714, 417942208512⟩, 18,
    [⟨⟨235435462066, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨73490599954, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨14516661682, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨103229594452, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r118270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279034621714 417942208512 :=
  path (face J) hinv route12r118270 (by decide +kernel)

/-- Row (2,12), `t = 118417 + 177147z`: buyer `279381438226 + 417942208512z`. -/
def route12r118417 : Chain :=
  ⟨⟨279381438226, 417942208512⟩, 18,
    [⟨⟨235728088498, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨147163885147, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨78576029515, 117546246144⟩, false, 13, 13⟩,
     ⟨⟨77518425115, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨103357900180, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨51678950068, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r118417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279381438226 417942208512 :=
  path (face J) hinv route12r118417 (by decide +kernel)

/-- Row (2,12), `t = 118573 + 177147z`: buyer `279749488402 + 417942208512z`. -/
def route12r118573 : Chain :=
  ⟨⟨279749488402, 417942208512⟩, 18,
    [⟨⟨206988122539, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r118573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279749488402 417942208512 :=
  path (face J) hinv route12r118573 (by decide +kernel)

/-- Row (2,12), `t = 118598 + 177147z`: buyer `279808470802 + 417942208512z`. -/
def route12r118598 : Chain :=
  ⟨⟨279808470802, 417942208512⟩, 18,
    [⟨⟨236088397234, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨51757940980, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨232910734420, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r118598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279808470802 417942208512 :=
  path (face J) hinv route12r118598 (by decide +kernel)

/-- Row (2,12), `t = 118657 + 177147z`: buyer `279947669266 + 417942208512z`. -/
def route12r118657 : Chain :=
  ⟨⟨279947669266, 417942208512⟩, 18,
    [⟨⟨236205845938, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨207134757595, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨38837767060, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨196616195506, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨65538731899, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r118657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 279947669266 417942208512 :=
  path (face J) hinv route12r118657 (by decide +kernel)

/-- Row (2,12), `t = 118816 + 177147z`: buyer `280322797330 + 417942208512z`. -/
def route12r118816 : Chain :=
  ⟨⟨280322797330, 417942208512⟩, 18,
    [⟨⟨166117213234, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨273752731, 408146688⟩, false, 8, 8⟩,
     ⟨⟨262506212587, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨42725620, 63700992⟩, true, 18, 18⟩,
     ⟨⟨103706158420, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r118816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280322797330 417942208512 :=
  path (face J) hinv route12r118816 (by decide +kernel)

/-- Row (2,12), `t = 118846 + 177147z`: buyer `280393576210 + 417942208512z`. -/
def route12r118846 : Chain :=
  ⟨⟨280393576210, 417942208512⟩, 18,
    [⟨⟨236582079922, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨116698886155, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨16410780820, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨207464686507, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r118846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280393576210 417942208512 :=
  path (face J) hinv route12r118846 (by decide +kernel)

/-- Row (2,12), `t = 118963 + 177147z`: buyer `280669613842 + 417942208512z`. -/
def route12r118963 : Chain :=
  ⟨⟨280669613842, 417942208512⟩, 18,
    [⟨⟨233627544235, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨49280809906, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨9240151915, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨51917232052, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r118963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280669613842 417942208512 :=
  path (face J) hinv route12r118963 (by decide +kernel)

/-- Row (2,12), `t = 119027 + 177147z`: buyer `280820608786 + 417942208512z`. -/
def route12r119027 : Chain :=
  ⟨⟨280820608786, 417942208512⟩, 18,
    [⟨⟨25972581268, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1623286162, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨256808971, 382205952⟩, false, 19, 19⟩,
     ⟨⟨207780650164, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r119027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 280820608786 417942208512 :=
  path (face J) hinv route12r119027 (by decide +kernel)

/-- Row (2,12), `t = 119125 + 177147z`: buyer `281051819794 + 417942208512z`. -/
def route12r119125 : Chain :=
  ⟨⟨281051819794, 417942208512⟩, 18,
    [⟨⟨65797225300, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨103975862203, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r119125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281051819794 417942208512 :=
  path (face J) hinv route12r119125 (by decide +kernel)

/-- Row (2,12), `t = 119270 + 177147z`: buyer `281393917714 + 417942208512z`. -/
def route12r119270 : Chain :=
  ⟨⟨281393917714, 417942208512⟩, 18,
    [⟨⟨104102422219, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨263509256242, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨65877314059, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨21959104690, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨117115225012, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r119270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281393917714 417942208512 :=
  path (face J) hinv route12r119270 (by decide +kernel)

/-- Row (2,12), `t = 119425 + 177147z`: buyer `281759608594 + 417942208512z`. -/
def route12r119425 : Chain :=
  ⟨⟨281759608594, 417942208512⟩, 18,
    [⟨⟨98944389298, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨104237710507, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨39089141515, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨208475421076, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r119425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281759608594 417942208512 :=
  path (face J) hinv route12r119425 (by decide +kernel)

/-- Row (2,12), `t = 119449 + 177147z`: buyer `281816231698 + 417942208512z`. -/
def route12r119449 : Chain :=
  ⟨⟨281816231698, 417942208512⟩, 18,
    [⟨⟨156387987604, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨52129329202, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r119449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281816231698 417942208512 :=
  path (face J) hinv route12r119449 (by decide +kernel)

/-- Row (2,12), `t = 119744 + 177147z`: buyer `282512224018 + 417942208512z`. -/
def route12r119744 : Chain :=
  ⟨⟨282512224018, 417942208512⟩, 18,
    [⟨⟨209032285195, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨16534780372, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨74406511675, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r119744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282512224018 417942208512 :=
  path (face J) hinv route12r119744 (by decide +kernel)

/-- Row (2,12), `t = 119770 + 177147z`: buyer `282573565714 + 417942208512z`. -/
def route12r119770 : Chain :=
  ⟨⟨282573565714, 417942208512⟩, 18,
    [⟨⟨238421446066, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨104538836116, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨209077671700, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨78404126923, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨49615111675, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r119770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282573565714 417942208512 :=
  path (face J) hinv route12r119770 (by decide +kernel)

/-- Row (2,12), `t = 119944 + 177147z`: buyer `282984083218 + 417942208512z`. -/
def route12r119944 : Chain :=
  ⟨⟨282984083218, 417942208512⟩, 18,
    [⟨⟨134306898868, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨198748766260, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨26172677035, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨104690708155, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r119944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282984083218 417942208512 :=
  path (face J) hinv route12r119944 (by decide +kernel)

/-- Row (2,12), `t = 120130 + 177147z`: buyer `283422912274 + 417942208512z`. -/
def route12r120130 : Chain :=
  ⟨⟨283422912274, 417942208512⟩, 18,
    [⟨⟨52426527058, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r120130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 283422912274 417942208512 :=
  path (face J) hinv route12r120130 (by decide +kernel)

/-- Row (2,12), `t = 120369 + 177147z`: buyer `283986784018 + 417942208512z`. -/
def route12r120369 : Chain :=
  ⟨⟨283986784018, 417942208512⟩, 18,
    [⟨⟨252432696907, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨66484331668, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨29548591867, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨118194367474, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨210123319924, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r120369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 283986784018 417942208512 :=
  path (face J) hinv route12r120369 (by decide +kernel)

/-- Row (2,12), `t = 120448 + 177147z`: buyer `284173168402 + 417942208512z`. -/
def route12r120448 : Chain :=
  ⟨⟨284173168402, 417942208512⟩, 18,
    [⟨⟨210261226699, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨88703955019, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r120448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284173168402 417942208512 :=
  path (face J) hinv route12r120448 (by decide +kernel)

/-- Row (2,12), `t = 120592 + 177147z`: buyer `284512907026 + 417942208512z`. -/
def route12r120592 : Chain :=
  ⟨⟨284512907026, 417942208512⟩, 18,
    [⟨⟨149866881067, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨157884450004, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨118413338347, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨105256300555, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r120592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284512907026 417942208512 :=
  path (face J) hinv route12r120592 (by decide +kernel)

/-- Row (2,12), `t = 120673 + 177147z`: buyer `284704010002 + 417942208512z`. -/
def route12r120673 : Chain :=
  ⟨⟨284704010002, 417942208512⟩, 18,
    [⟨⟨135123192244, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨199956725812, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨4937203090, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨52663499803, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r120673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284704010002 417942208512 :=
  path (face J) hinv route12r120673 (by decide +kernel)

/-- Row (2,12), `t = 120704 + 177147z`: buyer `284777148178 + 417942208512z`. -/
def route12r120704 : Chain :=
  ⟨⟨284777148178, 417942208512⟩, 18,
    [⟨⟨105354057259, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨210708114571, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3703853620, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨105354057268, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r120704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284777148178 417942208512 :=
  path (face J) hinv route12r120704 (by decide +kernel)

/-- Row (2,12), `t = 120767 + 177147z`: buyer `284925783826 + 417942208512z`. -/
def route12r120767 : Chain :=
  ⟨⟨284925783826, 417942208512⟩, 18,
    [⟨⟨240406130098, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨210818090827, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨210818090836, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r120767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 284925783826 417942208512 :=
  path (face J) hinv route12r120767 (by decide +kernel)

/-- Row (2,12), `t = 120961 + 177147z`: buyer `285383487250 + 417942208512z`. -/
def route12r120961 : Chain :=
  ⟨⟨285383487250, 417942208512⟩, 18,
    [⟨⟨240792317362, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨200433944395, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨79183780498, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨211156748011, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r120961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285383487250 417942208512 :=
  path (face J) hinv route12r120961 (by decide +kernel)

/-- Row (2,12), `t = 121150 + 177147z`: buyer `285829394194 + 417942208512z`. -/
def route12r121150 : Chain :=
  ⟨⟨285829394194, 417942208512⟩, 18,
    [⟨⟨52871669227, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r121150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285829394194 417942208512 :=
  path (face J) hinv route12r121150 (by decide +kernel)

/-- Row (2,12), `t = 121183 + 177147z`: buyer `285907250962 + 417942208512z`. -/
def route12r121183 : Chain :=
  ⟨⟨285907250962, 417942208512⟩, 18,
    [⟨⟨211544283547, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r121183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285907250962 417942208512 :=
  path (face J) hinv route12r121183 (by decide +kernel)

/-- Row (2,12), `t = 121456 + 177147z`: buyer `286551338770 + 417942208512z`. -/
def route12r121456 : Chain :=
  ⟨⟨286551338770, 417942208512⟩, 18,
    [⟨⟨241777692082, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨212020847506, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨212020847515, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r121456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 286551338770 417942208512 :=
  path (face J) hinv route12r121456 (by decide +kernel)

/-- Row (2,12), `t = 121661 + 177147z`: buyer `287034994450 + 417942208512z`. -/
def route12r121661 : Chain :=
  ⟨⟨287034994450, 417942208512⟩, 18,
    [⟨⟨106189353451, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r121661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287034994450 417942208512 :=
  path (face J) hinv route12r121661 (by decide +kernel)

/-- Row (2,12), `t = 121711 + 177147z`: buyer `287152959250 + 417942208512z`. -/
def route12r121711 : Chain :=
  ⟨⟨287152959250, 417942208512⟩, 18,
    [⟨⟨75628762930, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨201676701259, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨22408522363, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨212465989684, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r121711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287152959250 417942208512 :=
  path (face J) hinv route12r121711 (by decide +kernel)

/-- Row (2,12), `t = 121775 + 177147z`: buyer `287303954194 + 417942208512z`. -/
def route12r121775 : Chain :=
  ⟨⟨287303954194, 417942208512⟩, 18,
    [⟨⟨136357150132, 198359290368⟩, false, 9, 9⟩,
     ⟨⟨212577711634, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨7093924795, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨89681222098, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r121775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287303954194 417942208512 :=
  path (face J) hinv route12r121775 (by decide +kernel)

/-- Row (2,12), `t = 121984 + 177147z`: buyer `287797047058 + 417942208512z`. -/
def route12r121984 : Chain :=
  ⟨⟨287797047058, 417942208512⟩, 18,
    [⟨⟨113697598834, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨6654454795, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨212942553652, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r121984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287797047058 417942208512 :=
  path (face J) hinv route12r121984 (by decide +kernel)

/-- Row (2,12), `t = 122002 + 177147z`: buyer `287839514386 + 417942208512z`. -/
def route12r122002 : Chain :=
  ⟨⟨287839514386, 417942208512⟩, 18,
    [⟨⟨212973975451, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r122002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 287839514386 417942208512 :=
  path (face J) hinv route12r122002 (by decide +kernel)

/-- Row (2,12), `t = 122122 + 177147z`: buyer `288122629906 + 417942208512z`. -/
def route12r122122 : Chain :=
  ⟨⟨288122629906, 417942208512⟩, 18,
    [⟨⟨26647931764, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨239831386228, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨119915692939, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r122122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 288122629906 417942208512 :=
  path (face J) hinv route12r122122 (by decide +kernel)

/-- Row (2,12), `t = 122275 + 177147z`: buyer `288483602194 + 417942208512z`. -/
def route12r122275 : Chain :=
  ⟨⟨288483602194, 417942208512⟩, 18,
    [⟨⟨213450539419, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r122275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 288483602194 417942208512 :=
  path (face J) hinv route12r122275 (by decide +kernel)

/-- Row (2,12), `t = 122525 + 177147z`: buyer `289073426194 + 417942208512z`. -/
def route12r122525 : Chain :=
  ⟨⟨289073426194, 417942208512⟩, 18,
    [⟨⟨213886953307, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r122525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289073426194 417942208512 :=
  path (face J) hinv route12r122525 (by decide +kernel)

/-- Row (2,12), `t = 122530 + 177147z`: buyer `289085222674 + 417942208512z`. -/
def route12r122530 : Chain :=
  ⟨⟨289085222674, 417942208512⟩, 18,
    [⟨⟨90237240667, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨120316320532, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨213895681588, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r122530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289085222674 417942208512 :=
  path (face J) hinv route12r122530 (by decide +kernel)

/-- Row (2,12), `t = 122576 + 177147z`: buyer `289193750290 + 417942208512z`. -/
def route12r122576 : Chain :=
  ⟨⟨289193750290, 417942208512⟩, 18,
    [⟨⟨120361489714, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨152332510411, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨33851668978, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨33851668987, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨213975981739, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r122576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289193750290 417942208512 :=
  path (face J) hinv route12r122576 (by decide +kernel)

/-- Row (2,12), `t = 122743 + 177147z`: buyer `289587752722 + 417942208512z`. -/
def route12r122743 : Chain :=
  ⟨⟨289587752722, 417942208512⟩, 18,
    [⟨⟨244339666354, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨107133753106, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r122743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289587752722 417942208512 :=
  path (face J) hinv route12r122743 (by decide +kernel)

/-- Row (2,12), `t = 122765 + 177147z`: buyer `289639657234 + 417942208512z`. -/
def route12r122765 : Chain :=
  ⟨⟨289639657234, 417942208512⟩, 18,
    [⟨⟨28606385899, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨53576477659, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨214305910642, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r122765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289639657234 417942208512 :=
  path (face J) hinv route12r122765 (by decide +kernel)

/-- Row (2,12), `t = 122822 + 177147z`: buyer `289774137106 + 417942208512z`. -/
def route12r122822 : Chain :=
  ⟨⟨289774137106, 417942208512⟩, 18,
    [⟨⟨152638228594, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨83846683, 120932352⟩, true, 11, 11⟩,
     ⟨⟨107202706507, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨120603044818, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r122822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289774137106 417942208512 :=
  path (face J) hinv route12r122822 (by decide +kernel)

/-- Row (2,12), `t = 122835 + 177147z`: buyer `289804807954 + 417942208512z`. -/
def route12r122835 : Chain :=
  ⟨⟨289804807954, 417942208512⟩, 18,
    [⟨⟨257604273739, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨26803513243, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨135692786098, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨13584600370, 19591041024⟩, true, 12, 12⟩,
     ⟨⟨42934045627, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨107214053266, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r122835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 289804807954 417942208512 :=
  path (face J) hinv route12r122835 (by decide +kernel)

/-- Row (2,12), `t = 123038 + 177147z`: buyer `290283745042 + 417942208512z`. -/
def route12r123038 : Chain :=
  ⟨⟨290283745042, 417942208512⟩, 18,
    [⟨⟨57339999019, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨53695618651, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨214782474610, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r123038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290283745042 417942208512 :=
  path (face J) hinv route12r123038 (by decide +kernel)

/-- Row (2,12), `t = 123147 + 177147z`: buyer `290540908306 + 417942208512z`. -/
def route12r123147 : Chain :=
  ⟨⟨290540908306, 417942208512⟩, 18,
    [⟨⟨53743187764, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1259605963, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨80614781650, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r123147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290540908306 417942208512 :=
  path (face J) hinv route12r123147 (by decide +kernel)

/-- Row (2,12), `t = 123289 + 177147z`: buyer `290875928338 + 417942208512z`. -/
def route12r123289 : Chain :=
  ⟨⟨290875928338, 417942208512⟩, 18,
    [⟨⟨245426564530, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨107610317074, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r123289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290875928338 417942208512 :=
  path (face J) hinv route12r123289 (by decide +kernel)

/-- Row (2,12), `t = 123344 + 177147z`: buyer `291005689618 + 417942208512z`. -/
def route12r123344 : Chain :=
  ⟨⟨291005689618, 417942208512⟩, 18,
    [⟨⟨229930421428, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨25547824603, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨215316645211, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r123344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291005689618 417942208512 :=
  path (face J) hinv route12r123344 (by decide +kernel)

/-- Row (2,12), `t = 123617 + 177147z`: buyer `291649777426 + 417942208512z`. -/
def route12r123617 : Chain :=
  ⟨⟨291649777426, 417942208512⟩, 18,
    [⟨⟨215793209179, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r123617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291649777426 417942208512 :=
  path (face J) hinv route12r123617 (by decide +kernel)

/-- Row (2,12), `t = 123697 + 177147z`: buyer `291838521106 + 417942208512z`. -/
def route12r123697 : Chain :=
  ⟨⟨291838521106, 417942208512⟩, 18,
    [⟨⟨273290027995, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨8540313355, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨107966430811, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r123697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291838521106 417942208512 :=
  path (face J) hinv route12r123697 (by decide +kernel)

/-- Row (2,12), `t = 123742 + 177147z`: buyer `291944689426 + 417942208512z`. -/
def route12r123742 : Chain :=
  ⟨⟨291944689426, 417942208512⟩, 18,
    [⟨⟨246328331698, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨216011416114, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨54002854027, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨216011416123, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r123742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 291944689426 417942208512 :=
  path (face J) hinv route12r123742 (by decide +kernel)

/-- Row (2,12), `t = 123797 + 177147z`: buyer `292074450706 + 417942208512z`. -/
def route12r123797 : Chain :=
  ⟨⟨292074450706, 417942208512⟩, 18,
    [⟨⟨216107427124, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨51283305460, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨162080570386, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r123797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292074450706 417942208512 :=
  path (face J) hinv route12r123797 (by decide +kernel)

/-- Row (2,12), `t = 123832 + 177147z`: buyer `292157026066 + 417942208512z`. -/
def route12r123832 : Chain :=
  ⟨⟨292157026066, 417942208512⟩, 18,
    [⟨⟨108084262555, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨60797397682, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨15199349419, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨60797397691, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r123832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292157026066 417942208512 :=
  path (face J) hinv route12r123832 (by decide +kernel)

/-- Row (2,12), `t = 123858 + 177147z`: buyer `292218367762 + 417942208512z`. -/
def route12r123858 : Chain :=
  ⟨⟨292218367762, 417942208512⟩, 18,
    [⟨⟨27026739019, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨40540107988, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨27026738866, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨205234299442, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r123858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 292218367762 417942208512 :=
  path (face J) hinv route12r123858 (by decide +kernel)

/-- Row (2,12), `t = 124331 + 177147z`: buyer `293334314770 + 417942208512z`. -/
def route12r124331 : Chain :=
  ⟨⟨293334314770, 417942208512⟩, 18,
    [⟨⟨217039607227, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨81389852731, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨54259901812, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r124331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293334314770 417942208512 :=
  path (face J) hinv route12r124331 (by decide +kernel)

/-- Row (2,12), `t = 124358 + 177147z`: buyer `293398015762 + 417942208512z`. -/
def route12r124358 : Chain :=
  ⟨⟨293398015762, 417942208512⟩, 18,
    [⟨⟨108543369970, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r124358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293398015762 417942208512 :=
  path (face J) hinv route12r124358 (by decide +kernel)

/-- Row (2,12), `t = 124423 + 177147z`: buyer `293551370002 + 417942208512z`. -/
def route12r124423 : Chain :=
  ⟨⟨293551370002, 417942208512⟩, 18,
    [⟨⟨217200207547, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨137447006347, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨45815668795, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨30543779188, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r124423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293551370002 417942208512 :=
  path (face J) hinv route12r124423 (by decide +kernel)

/-- Row (2,12), `t = 124426 + 177147z`: buyer `293558447890 + 417942208512z`. -/
def route12r124426 : Chain :=
  ⟨⟨293558447890, 417942208512⟩, 18,
    [⟨⟨122178062539, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨45816773419, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨57986853931, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨54301361131, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r124426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293558447890 417942208512 :=
  path (face J) hinv route12r124426 (by decide +kernel)

/-- Row (2,12), `t = 124516 + 177147z`: buyer `293770784530 + 417942208512z`. -/
def route12r124516 : Chain :=
  ⟨⟨293770784530, 417942208512⟩, 18,
    [⟨⟨247869099442, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨38685864628, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨402977755, 573308928⟩, false, 18, 18⟩,
     ⟨⟨108681276763, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r124516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293770784530 417942208512 :=
  path (face J) hinv route12r124516 (by decide +kernel)

/-- Row (2,12), `t = 124561 + 177147z`: buyer `293876952850 + 417942208512z`. -/
def route12r124561 : Chain :=
  ⟨⟨293876952850, 417942208512⟩, 18,
    [⟨⟨247958678962, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨217441108018, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨54360277012, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨217441108027, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r124561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 293876952850 417942208512 :=
  path (face J) hinv route12r124561 (by decide +kernel)

/-- Row (2,12), `t = 124668 + 177147z`: buyer `294129397522 + 417942208512z`. -/
def route12r124668 : Chain :=
  ⟨⟨294129397522, 417942208512⟩, 18,
    [⟨⟨19366544692, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15301961227, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨40805229970, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨217627893172, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r124668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 294129397522 417942208512 :=
  path (face J) hinv route12r124668 (by decide +kernel)

/-- Row (2,12), `t = 124723 + 177147z`: buyer `294259158802 + 417942208512z`. -/
def route12r124723 : Chain :=
  ⟨⟨294259158802, 417942208512⟩, 18,
    [⟨⟨91852272091, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨27215488027, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r124723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 294259158802 417942208512 :=
  path (face J) hinv route12r124723 (by decide +kernel)

/-- Row (2,12), `t = 124793 + 177147z`: buyer `294424309522 + 417942208512z`. -/
def route12r124793 : Chain :=
  ⟨⟨294424309522, 417942208512⟩, 18,
    [⟨⟨137855735227, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨85192219, 120932352⟩, true, 11, 11⟩,
     ⟨⟨217846100116, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r124793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 294424309522 417942208512 :=
  path (face J) hinv route12r124793 (by decide +kernel)

/-- Row (2,12), `t = 124936 + 177147z`: buyer `294761688850 + 417942208512z`. -/
def route12r124936 : Chain :=
  ⟨⟨294761688850, 417942208512⟩, 18,
    [⟨⟨92009135611, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨218095728859, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r124936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 294761688850 417942208512 :=
  path (face J) hinv route12r124936 (by decide +kernel)

/-- Row (2,12), `t = 124941 + 177147z`: buyer `294773485330 + 417942208512z`. -/
def route12r124941 : Chain :=
  ⟨⟨294773485330, 417942208512⟩, 18,
    [⟨⟨262020875851, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨122683757140, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨218104457140, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r124941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 294773485330 417942208512 :=
  path (face J) hinv route12r124941 (by decide +kernel)

/-- Row (2,12), `t = 125316 + 177147z`: buyer `295658221330 + 417942208512z`. -/
def route12r125316 : Chain :=
  ⟨⟨295658221330, 417942208512⟩, 18,
    [⟨⟨218759077963, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨30762995122, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨123051981268, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨207650218546, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r125316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 295658221330 417942208512 :=
  path (face J) hinv route12r125316 (by decide +kernel)

/-- Row (2,12), `t = 125398 + 177147z`: buyer `295851683602 + 417942208512z`. -/
def route12r125398 : Chain :=
  ⟨⟨295851683602, 417942208512⟩, 18,
    [⟨⟨103893046642, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨123132499723, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨27362777716, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r125398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 295851683602 417942208512 :=
  path (face J) hinv route12r125398 (by decide +kernel)

/-- Row (2,12), `t = 125597 + 177147z`: buyer `296321183506 + 417942208512z`. -/
def route12r125597 : Chain :=
  ⟨⟨296321183506, 417942208512⟩, 18,
    [⟨⟨156086878555, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨82218602548, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨20554650667, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨219249607186, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r125597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 296321183506 417942208512 :=
  path (face J) hinv route12r125597 (by decide +kernel)

/-- Row (2,12), `t = 126181 + 177147z`: buyer `297699012370 + 417942208512z`. -/
def route12r126181 : Chain :=
  ⟨⟨297699012370, 417942208512⟩, 18,
    [⟨⟨156812648491, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨220269070027, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r126181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297699012370 417942208512 :=
  path (face J) hinv route12r126181 (by decide +kernel)

/-- Row (2,12), `t = 126217 + 177147z`: buyer `297783947026 + 417942208512z`. -/
def route12r126217 : Chain :=
  ⟨⟨297783947026, 417942208512⟩, 18,
    [⟨⟨123936701419, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨110165956372, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨27541489204, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r126217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297783947026 417942208512 :=
  path (face J) hinv route12r126217 (by decide +kernel)

/-- Row (2,12), `t = 126283 + 177147z`: buyer `297939660562 + 417942208512z`. -/
def route12r126283 : Chain :=
  ⟨⟨297939660562, 417942208512⟩, 18,
    [⟨⟨13078284139, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨52313136562, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨220447126900, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r126283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297939660562 417942208512 :=
  path (face J) hinv route12r126283 (by decide +kernel)

/-- Row (2,12), `t = 126306 + 177147z`: buyer `297993924370 + 417942208512z`. -/
def route12r126306 : Chain :=
  ⟨⟨297993924370, 417942208512⟩, 18,
    [⟨⟨220487276971, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨29431498699, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨248048186635, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨124024093300, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r126306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 297993924370 417942208512 :=
  path (face J) hinv route12r126306 (by decide +kernel)

/-- Row (2,12), `t = 126370 + 177147z`: buyer `298144919314 + 417942208512z`. -/
def route12r126370 : Chain :=
  ⟨⟨298144919314, 417942208512⟩, 18,
    [⟨⟨27574874866, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34899451003, 48922361856⟩, false, 26, 26⟩], 18⟩

theorem row12r126370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298144919314 417942208512 :=
  path (face J) hinv route12r126370 (by decide +kernel)

/-- Row (2,12), `t = 126381 + 177147z`: buyer `298170871570 + 417942208512z`. -/
def route12r126381 : Chain :=
  ⟨⟨298170871570, 417942208512⟩, 18,
    [⟨⟨265040774731, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨110309100571, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r126381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298170871570 417942208512 :=
  path (face J) hinv route12r126381 (by decide +kernel)

/-- Row (2,12), `t = 126529 + 177147z`: buyer `298520047378 + 417942208512z`. -/
def route12r126529 : Chain :=
  ⟨⟨298520047378, 417942208512⟩, 18,
    [⟨⟨69886723483, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨110438279083, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r126529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298520047378 417942208512 :=
  path (face J) hinv route12r126529 (by decide +kernel)

/-- Row (2,12), `t = 126631 + 177147z`: buyer `298760695570 + 417942208512z`. -/
def route12r126631 : Chain :=
  ⟨⟨298760695570, 417942208512⟩, 18,
    [⟨⟨110527307515, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r126631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298760695570 417942208512 :=
  path (face J) hinv route12r126631 (by decide +kernel)

/-- Row (2,12), `t = 126658 + 177147z`: buyer `298824396562 + 417942208512z`. -/
def route12r126658 : Chain :=
  ⟨⟨298824396562, 417942208512⟩, 18,
    [⟨⟨23319324955, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨55275436882, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨221101747732, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r126658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298824396562 417942208512 :=
  path (face J) hinv route12r126658 (by decide +kernel)

/-- Row (2,12), `t = 126677 + 177147z`: buyer `298869223186 + 417942208512z`. -/
def route12r126677 : Chain :=
  ⟨⟨298869223186, 417942208512⟩, 18,
    [⟨⟨27641864395, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨186582584692, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r126677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298869223186 417942208512 :=
  path (face J) hinv route12r126677 (by decide +kernel)

/-- Row (2,12), `t = 126689 + 177147z`: buyer `298897534738 + 417942208512z`. -/
def route12r126689 : Chain :=
  ⟨⟨298897534738, 417942208512⟩, 18,
    [⟨⟨69975097291, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨23325032395, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨124400172916, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨221155863058, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r126689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 298897534738 417942208512 :=
  path (face J) hinv route12r126689 (by decide +kernel)

/-- Row (2,12), `t = 126898 + 177147z`: buyer `299390627602 + 417942208512z`. -/
def route12r126898 : Chain :=
  ⟨⟨299390627602, 417942208512⟩, 18,
    [⟨⟨105135803380, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨221520705067, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r126898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 299390627602 417942208512 :=
  path (face J) hinv route12r126898 (by decide +kernel)

/-- Row (2,12), `t = 127015 + 177147z`: buyer `299666665234 + 417942208512z`. -/
def route12r127015 : Chain :=
  ⟨⟨299666665234, 417942208512⟩, 18,
    [⟨⟨62360141275, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨187080423922, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨110862473428, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨55431236692, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r127015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 299666665234 417942208512 :=
  path (face J) hinv route12r127015 (by decide +kernel)

/-- Row (2,12), `t = 127141 + 177147z`: buyer `299963936530 + 417942208512z`. -/
def route12r127141 : Chain :=
  ⟨⟨299963936530, 417942208512⟩, 18,
    [⟨⟨158005694962, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨105337129906, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨2777443858, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨110972449684, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r127141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 299963936530 417942208512 :=
  path (face J) hinv route12r127141 (by decide +kernel)

/-- Row (2,12), `t = 127177 + 177147z`: buyer `300048871186 + 417942208512z`. -/
def route12r127177 : Chain :=
  ⟨⟨300048871186, 417942208512⟩, 18,
    [⟨⟨52683478066, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨11707439572, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨20813225842, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨111003871483, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r127177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300048871186 417942208512 :=
  path (face J) hinv route12r127177 (by decide +kernel)

/-- Row (2,12), `t = 127370 + 177147z`: buyer `300504215314 + 417942208512z`. -/
def route12r127370 : Chain :=
  ⟨⟨300504215314, 417942208512⟩, 18,
    [⟨⟨211053715003, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨222344654491, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r127370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300504215314 417942208512 :=
  path (face J) hinv route12r127370 (by decide +kernel)

/-- Row (2,12), `t = 127414 + 177147z`: buyer `300608024338 + 417942208512z`. -/
def route12r127414 : Chain :=
  ⟨⟨300608024338, 417942208512⟩, 18,
    [⟨⟨111210731659, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨111210731668, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r127414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300608024338 417942208512 :=
  path (face J) hinv route12r127414 (by decide +kernel)

/-- Row (2,12), `t = 127444 + 177147z`: buyer `300678803218 + 417942208512z`. -/
def route12r127444 : Chain :=
  ⟨⟨300678803218, 417942208512⟩, 18,
    [⟨⟨105588166834, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨70392111220, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨222473833003, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r127444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300678803218 417942208512 :=
  path (face J) hinv route12r127444 (by decide +kernel)

/-- Row (2,12), `t = 127477 + 177147z`: buyer `300756659986 + 417942208512z`. -/
def route12r127477 : Chain :=
  ⟨⟨300756659986, 417942208512⟩, 18,
    [⟨⟨253763431858, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨222531439627, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨62586967474, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨222531439636, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r127477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300756659986 417942208512 :=
  path (face J) hinv route12r127477 (by decide +kernel)

/-- Row (2,12), `t = 127625 + 177147z`: buyer `301105835794 + 417942208512z`. -/
def route12r127625 : Chain :=
  ⟨⟨301105835794, 417942208512⟩, 18,
    [⟨⟨29738847979, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨29738847988, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨222789796660, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r127625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301105835794 417942208512 :=
  path (face J) hinv route12r127625 (by decide +kernel)

/-- Row (2,12), `t = 127643 + 177147z`: buyer `301148303122 + 417942208512z`. -/
def route12r127643 : Chain :=
  ⟨⟨301148303122, 417942208512⟩, 18,
    [⟨⟨158629558843, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨222821218459, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r127643_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301148303122 417942208512 :=
  path (face J) hinv route12r127643 (by decide +kernel)

/-- Row (2,12), `t = 127687 + 177147z`: buyer `301252112146 + 417942208512z`. -/
def route12r127687 : Chain :=
  ⟨⟨301252112146, 417942208512⟩, 18,
    [⟨⟨35263164475, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7836258772, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨111449013652, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r127687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301252112146 417942208512 :=
  path (face J) hinv route12r127687 (by decide +kernel)

/-- Row (2,12), `t = 127781 + 177147z`: buyer `301473885970 + 417942208512z`. -/
def route12r127781 : Chain :=
  ⟨⟨301473885970, 417942208512⟩, 18,
    [⟨⟨223062118930, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨27882764722, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨282312994267, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r127781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 301473885970 417942208512 :=
  path (face J) hinv route12r127781 (by decide +kernel)

/-- Row (2,12), `t = 128008 + 177147z`: buyer `302009446162 + 417942208512z`. -/
def route12r128008 : Chain :=
  ⟨⟨302009446162, 417942208512⟩, 18,
    [⟨⟨254820470194, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨83796893524, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨27932297842, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r128008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 302009446162 417942208512 :=
  path (face J) hinv route12r128008 (by decide +kernel)

/-- Row (2,12), `t = 128203 + 177147z`: buyer `302469508882 + 417942208512z`. -/
def route12r128203 : Chain :=
  ⟨⟨302469508882, 417942208512⟩, 18,
    [⟨⟨106217001739, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨119494127026, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨31471704235, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨111899392786, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r128203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 302469508882 417942208512 :=
  path (face J) hinv route12r128203 (by decide +kernel)

/-- Row (2,12), `t = 128228 + 177147z`: buyer `302528491282 + 417942208512z`. -/
def route12r128228 : Chain :=
  ⟨⟨302528491282, 417942208512⟩, 18,
    [⟨⟨55960606738, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39839142907, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨283300571764, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨188867047627, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨251822730331, 347892350976⟩, true, 32, 32⟩], 18⟩

theorem row12r128228_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 302528491282 417942208512 :=
  path (face J) hinv route12r128228 (by decide +kernel)

/-- Row (2,12), `t = 128246 + 177147z`: buyer `302570958610 + 417942208512z`. -/
def route12r128246 : Chain :=
  ⟨⟨302570958610, 417942208512⟩, 18,
    [⟨⟨125929039924, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1400791474, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨111936924379, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r128246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 302570958610 417942208512 :=
  path (face J) hinv route12r128246 (by decide +kernel)

/-- Row (2,12), `t = 128513 + 177147z`: buyer `303200890642 + 417942208512z`. -/
def route12r128513 : Chain :=
  ⟨⟨303200890642, 417942208512⟩, 18,
    [⟨⟨159710757211, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨224339938795, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r128513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303200890642 417942208512 :=
  path (face J) hinv route12r128513 (by decide +kernel)

/-- Row (2,12), `t = 128518 + 177147z`: buyer `303212687122 + 417942208512z`. -/
def route12r128518 : Chain :=
  ⟨⟨303212687122, 417942208512⟩, 18,
    [⟨⟨56087166763, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1314542971, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨7887257803, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨53238990331, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r128518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303212687122 417942208512 :=
  path (face J) hinv route12r128518 (by decide +kernel)

/-- Row (2,12), `t = 128593 + 177147z`: buyer `303389634322 + 417942208512z`. -/
def route12r128593 : Chain :=
  ⟨⟨303389634322, 417942208512⟩, 18,
    [⟨⟨168359693428, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨56119897810, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r128593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303389634322 417942208512 :=
  path (face J) hinv route12r128593 (by decide +kernel)

/-- Row (2,12), `t = 128638 + 177147z`: buyer `303495802642 + 417942208512z`. -/
def route12r128638 : Chain :=
  ⟨⟨303495802642, 417942208512⟩, 18,
    [⟨⟨256074583474, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨168418609300, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨224558145739, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r128638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303495802642 417942208512 :=
  path (face J) hinv route12r128638 (by decide +kernel)

/-- Row (2,12), `t = 128735 + 177147z`: buyer `303724654354 + 417942208512z`. -/
def route12r128735 : Chain :=
  ⟨⟨303724654354, 417942208512⟩, 18,
    [⟨⟨256267677106, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨28090934290, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨39996662356, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨79993324603, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r128735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303724654354 417942208512 :=
  path (face J) hinv route12r128735 (by decide +kernel)

/-- Row (2,12), `t = 128749 + 177147z`: buyer `303757684498 + 417942208512z`. -/
def route12r128749 : Chain :=
  ⟨⟨303757684498, 417942208512⟩, 18,
    [⟨⟨71112910132, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨94817213515, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨112375956754, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r128749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303757684498 417942208512 :=
  path (face J) hinv route12r128749 (by decide +kernel)

/-- Row (2,12), `t = 128786 + 177147z`: buyer `303844978450 + 417942208512z`. -/
def route12r128786 : Chain :=
  ⟨⟨303844978450, 417942208512⟩, 18,
    [⟨⟨224816502763, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r128786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303844978450 417942208512 :=
  path (face J) hinv route12r128786 (by decide +kernel)

/-- Row (2,12), `t = 128815 + 177147z`: buyer `303913398034 + 417942208512z`. -/
def route12r128815 : Chain :=
  ⟨⟨303913398034, 417942208512⟩, 18,
    [⟨⟨60032276155, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨112433563387, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r128815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303913398034 417942208512 :=
  path (face J) hinv route12r128815 (by decide +kernel)

/-- Row (2,12), `t = 128827 + 177147z`: buyer `303941709586 + 417942208512z`. -/
def route12r128827 : Chain :=
  ⟨⟨303941709586, 417942208512⟩, 18,
    [⟨⟨47437328242, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨56222018731, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨224888074642, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r128827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 303941709586 417942208512 :=
  path (face J) hinv route12r128827 (by decide +kernel)

/-- Row (2,12), `t = 128983 + 177147z`: buyer `304309759762 + 417942208512z`. -/
def route12r128983 : Chain :=
  ⟨⟨304309759762, 417942208512⟩, 18,
    [⟨⟨112580198452, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨142484314420, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨112580198164, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨189979084891, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r128983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304309759762 417942208512 :=
  path (face J) hinv route12r128983 (by decide +kernel)

/-- Row (2,12), `t = 129022 + 177147z`: buyer `304401772306 + 417942208512z`. -/
def route12r129022 : Chain :=
  ⟨⟨304401772306, 417942208512⟩, 18,
    [⟨⟨180386235442, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨11877282955, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨45096558868, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨112614238738, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r129022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304401772306 417942208512 :=
  path (face J) hinv route12r129022 (by decide +kernel)

/-- Row (2,12), `t = 129029 + 177147z`: buyer `304418287378 + 417942208512z`. -/
def route12r129029 : Chain :=
  ⟨⟨304418287378, 417942208512⟩, 18,
    [⟨⟨95023419067, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨67648508299, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨5279078836, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨112620348532, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r129029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304418287378 417942208512 :=
  path (face J) hinv route12r129029 (by decide +kernel)

/-- Row (2,12), `t = 129059 + 177147z`: buyer `304489066258 + 417942208512z`. -/
def route12r129059 : Chain :=
  ⟨⟨304489066258, 417942208512⟩, 18,
    [⟨⟨225293066731, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r129059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 304489066258 417942208512 :=
  path (face J) hinv route12r129059 (by decide +kernel)

/-- Row (2,12), `t = 129294 + 177147z`: buyer `305043500818 + 417942208512z`. -/
def route12r129294 : Chain :=
  ⟨⟨305043500818, 417942208512⟩, 18,
    [⟨⟨35706966715, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨241022025739, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨253916207794, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨56425823947, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨142827866866, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r129294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305043500818 417942208512 :=
  path (face J) hinv route12r129294 (by decide +kernel)

/-- Row (2,12), `t = 129302 + 177147z`: buyer `305062375186 + 417942208512z`. -/
def route12r129302 : Chain :=
  ⟨⟨305062375186, 417942208512⟩, 18,
    [⟨⟨71418352123, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨84643972498, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨31741489675, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨19615636, 26873856⟩, true, 12, 12⟩,
     ⟨⟨112858630516, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r129302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305062375186 417942208512 :=
  path (face J) hinv route12r129302 (by decide +kernel)

/-- Row (2,12), `t = 129361 + 177147z`: buyer `305201573650 + 417942208512z`. -/
def route12r129361 : Chain :=
  ⟨⟨305201573650, 417942208512⟩, 18,
    [⟨⟨112910127355, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r129361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305201573650 417942208512 :=
  path (face J) hinv route12r129361 (by decide +kernel)

/-- Row (2,12), `t = 129457 + 177147z`: buyer `305428066066 + 417942208512z`. -/
def route12r129457 : Chain :=
  ⟨⟨305428066066, 417942208512⟩, 18,
    [⟨⟨143007928507, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨225987837643, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r129457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305428066066 417942208512 :=
  path (face J) hinv route12r129457 (by decide +kernel)

/-- Row (2,12), `t = 129531 + 177147z`: buyer `305602653970 + 417942208512z`. -/
def route12r129531 : Chain :=
  ⟨⟨305602653970, 417942208512⟩, 18,
    [⟨⟨226117016155, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r129531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305602653970 417942208512 :=
  path (face J) hinv route12r129531 (by decide +kernel)

/-- Row (2,12), `t = 129544 + 177147z`: buyer `305633324818 + 417942208512z`. -/
def route12r129544 : Chain :=
  ⟨⟨305633324818, 417942208512⟩, 18,
    [⟨⟨60372014779, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨17888004379, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨56534927419, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r129544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305633324818 417942208512 :=
  path (face J) hinv route12r129544 (by decide +kernel)

/-- Row (2,12), `t = 129547 + 177147z`: buyer `305640402706 + 417942208512z`. -/
def route12r129547 : Chain :=
  ⟨⟨305640402706, 417942208512⟩, 18,
    [⟨⟨56536236658, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20124470962, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨56536236532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨254413064971, 347892350976⟩, true, 32, 32⟩], 18⟩

theorem row12r129547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305640402706 417942208512 :=
  path (face J) hinv route12r129547 (by decide +kernel)

/-- Row (2,12), `t = 129591 + 177147z`: buyer `305744211730 + 417942208512z`. -/
def route12r129591 : Chain :=
  ⟨⟨305744211730, 417942208512⟩, 18,
    [⟨⟨257971678642, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨161050448971, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨113110877746, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨190874606194, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r129591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305744211730 417942208512 :=
  path (face J) hinv route12r129591 (by decide +kernel)

/-- Row (2,12), `t = 129592 + 177147z`: buyer `305746571026 + 417942208512z`. -/
def route12r129592 : Chain :=
  ⟨⟨305746571026, 417942208512⟩, 18,
    [⟨⟨226223501131, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨30197192203, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨63625359691, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨838810891, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨71578529659, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r129592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305746571026 417942208512 :=
  path (face J) hinv route12r129592 (by decide +kernel)

/-- Row (2,12), `t = 129638 + 177147z`: buyer `305855098642 + 417942208512z`. -/
def route12r129638 : Chain :=
  ⟨⟨305855098642, 417942208512⟩, 18,
    [⟨⟨286415748523, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨6712869106, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨226303801300, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r129638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305855098642 417942208512 :=
  path (face J) hinv route12r129638 (by decide +kernel)

/-- Row (2,12), `t = 130032 + 177147z`: buyer `306784661266 + 417942208512z`. -/
def route12r130032 : Chain :=
  ⟨⟨306784661266, 417942208512⟩, 18,
    [⟨⟨95762076859, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨113495794795, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r130032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306784661266 417942208512 :=
  path (face J) hinv route12r130032 (by decide +kernel)

/-- Row (2,12), `t = 130044 + 177147z`: buyer `306812972818 + 417942208512z`. -/
def route12r130044 : Chain :=
  ⟨⟨306812972818, 417942208512⟩, 18,
    [⟨⟨56753134363, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r130044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306812972818 417942208512 :=
  path (face J) hinv route12r130044 (by decide +kernel)

/-- Row (2,12), `t = 130091 + 177147z`: buyer `306923859730 + 417942208512z`. -/
def route12r130091 : Chain :=
  ⟨⟨306923859730, 417942208512⟩, 18,
    [⟨⟨6736326139, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨113547291634, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r130091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 306923859730 417942208512 :=
  path (face J) hinv route12r130091 (by decide +kernel)

/-- Row (2,12), `t = 130282 + 177147z`: buyer `307374485266 + 417942208512z`. -/
def route12r130282 : Chain :=
  ⟨⟨307374485266, 417942208512⟩, 18,
    [⟨⟨53969731291, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨2248738804, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨113714001739, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r130282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 307374485266 417942208512 :=
  path (face J) hinv route12r130282 (by decide +kernel)

/-- Row (2,12), `t = 130294 + 177147z`: buyer `307402796818 + 417942208512z`. -/
def route12r130294 : Chain :=
  ⟨⟨307402796818, 417942208512⟩, 18,
    [⟨⟨95955026347, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨20240513371, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨227448951346, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r130294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 307402796818 417942208512 :=
  path (face J) hinv route12r130294 (by decide +kernel)

/-- Row (2,12), `t = 130394 + 177147z`: buyer `307638726418 + 417942208512z`. -/
def route12r130394 : Chain :=
  ⟨⟨307638726418, 417942208512⟩, 18,
    [⟨⟨108032255092, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨64019114155, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨113811758452, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r130394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 307638726418 417942208512 :=
  path (face J) hinv route12r130394 (by decide +kernel)

/-- Row (2,12), `t = 130555 + 177147z`: buyer `308018573074 + 417942208512z`. -/
def route12r130555 : Chain :=
  ⟨⟨308018573074, 417942208512⟩, 18,
    [⟨⟨85464212788, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨113952283723, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r130555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308018573074 417942208512 :=
  path (face J) hinv route12r130555 (by decide +kernel)

/-- Row (2,12), `t = 130684 + 177147z`: buyer `308322922258 + 417942208512z`. -/
def route12r130684 : Chain :=
  ⟨⟨308322922258, 417942208512⟩, 18,
    [⟨⟨228129757003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨108272521396, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r130684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308322922258 417942208512 :=
  path (face J) hinv route12r130684 (by decide +kernel)

/-- Row (2,12), `t = 130699 + 177147z`: buyer `308358311698 + 417942208512z`. -/
def route12r130699 : Chain :=
  ⟨⟨308358311698, 417942208512⟩, 18,
    [⟨⟨260177325490, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨57038985460, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨256675434580, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r130699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308358311698 417942208512 :=
  path (face J) hinv route12r130699 (by decide +kernel)

/-- Row (2,12), `t = 130855 + 177147z`: buyer `308726361874 + 417942208512z`. -/
def route12r130855 : Chain :=
  ⟨⟨308726361874, 417942208512⟩, 18,
    [⟨⟨121965970123, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨60982985035, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨228428264116, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r130855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308726361874 417942208512 :=
  path (face J) hinv route12r130855 (by decide +kernel)

/-- Row (2,12), `t = 130917 + 177147z`: buyer `308872638226 + 417942208512z`. -/
def route12r130917 : Chain :=
  ⟨⟨308872638226, 417942208512⟩, 18,
    [⟨⟨274553456203, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨64275888916, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13558197835, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨669540628, 905969664⟩, true, 25, 25⟩,
     ⟨⟨114268247380, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r130917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 308872638226 417942208512 :=
  path (face J) hinv route12r130917 (by decide +kernel)

/-- Row (2,12), `t = 131144 + 177147z`: buyer `309408198418 + 417942208512z`. -/
def route12r131144 : Chain :=
  ⟨⟨309408198418, 417942208512⟩, 18,
    [⟨⟨114466379275, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨144871511284, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r131144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309408198418 417942208512 :=
  path (face J) hinv route12r131144 (by decide +kernel)

/-- Row (2,12), `t = 131203 + 177147z`: buyer `309547396882 + 417942208512z`. -/
def route12r131203 : Chain :=
  ⟨⟨309547396882, 417942208512⟩, 18,
    [⟨⟨114517876123, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r131203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309547396882 417942208512 :=
  path (face J) hinv route12r131203 (by decide +kernel)

/-- Row (2,12), `t = 131248 + 177147z`: buyer `309653565202 + 417942208512z`. -/
def route12r131248 : Chain :=
  ⟨⟨309653565202, 417942208512⟩, 18,
    [⟨⟨108739797931, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨229114306747, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r131248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309653565202 417942208512 :=
  path (face J) hinv route12r131248 (by decide +kernel)

/-- Row (2,12), `t = 131275 + 177147z`: buyer `309717266194 + 417942208512z`. -/
def route12r131275 : Chain :=
  ⟨⟨309717266194, 417942208512⟩, 18,
    [⟨⟨257806619380, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨28645179931, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r131275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 309717266194 417942208512 :=
  path (face J) hinv route12r131275 (by decide +kernel)

/-- Row (2,12), `t = 131924 + 177147z`: buyer `311248449298 + 417942208512z`. -/
def route12r131924 : Chain :=
  ⟨⟨311248449298, 417942208512⟩, 18,
    [⟨⟨218599733908, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨4048143220, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨32385145771, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨230294369908, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r131924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311248449298 417942208512 :=
  path (face J) hinv route12r131924 (by decide +kernel)

/-- Row (2,12), `t = 131956 + 177147z`: buyer `311323946770 + 417942208512z`. -/
def route12r131956 : Chain :=
  ⟨⟨311323946770, 417942208512⟩, 18,
    [⟨⟨92244132370, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨172762673140, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨24626210635, 33059881728⟩, false, 8, 8⟩,
     ⟨⟨115175115451, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨86381336692, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨115175115442, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r131956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311323946770 417942208512 :=
  path (face J) hinv route12r131956 (by decide +kernel)

/-- Row (2,12), `t = 132016 + 177147z`: buyer `311465504530 + 417942208512z`. -/
def route12r132016 : Chain :=
  ⟨⟨311465504530, 417942208512⟩, 18,
    [⟨⟨30762025138, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨230454970219, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r132016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311465504530 417942208512 :=
  path (face J) hinv route12r132016 (by decide +kernel)

/-- Row (2,12), `t = 132022 + 177147z`: buyer `311479660306 + 417942208512z`. -/
def route12r132022 : Chain :=
  ⟨⟨311479660306, 417942208512⟩, 18,
    [⟨⟨54690530203, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨115232722075, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r132022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311479660306 417942208512 :=
  path (face J) hinv route12r132022 (by decide +kernel)

/-- Row (2,12), `t = 132137 + 177147z`: buyer `311750979346 + 417942208512z`. -/
def route12r132137 : Chain :=
  ⟨⟨311750979346, 417942208512⟩, 18,
    [⟨⟨263039888818, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨115333097266, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41053626964, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨82107253819, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r132137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311750979346 417942208512 :=
  path (face J) hinv route12r132137 (by decide +kernel)

/-- Row (2,12), `t = 132199 + 177147z`: buyer `311897255698 + 417942208512z`. -/
def route12r132199 : Chain :=
  ⟨⟨311897255698, 417942208512⟩, 18,
    [⟨⟨92414001682, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨57693606292, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨259621228747, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨54763852852, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r132199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311897255698 417942208512 :=
  path (face J) hinv route12r132199 (by decide +kernel)

/-- Row (2,12), `t = 132215 + 177147z`: buyer `311935004434 + 417942208512z`. -/
def route12r132215 : Chain :=
  ⟨⟨311935004434, 417942208512⟩, 18,
    [⟨⟨43275441682, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨219081923506, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨230802355675, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r132215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 311935004434 417942208512 :=
  path (face J) hinv route12r132215 (by decide +kernel)

/-- Row (2,12), `t = 132259 + 177147z`: buyer `312038813458 + 417942208512z`. -/
def route12r132259 : Chain :=
  ⟨⟨312038813458, 417942208512⟩, 18,
    [⟨⟨115439582251, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨115439581972, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨115439582260, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r132259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312038813458 417942208512 :=
  path (face J) hinv route12r132259 (by decide +kernel)

/-- Row (2,12), `t = 132296 + 177147z`: buyer `312126107410 + 417942208512z`. -/
def route12r132296 : Chain :=
  ⟨⟨312126107410, 417942208512⟩, 18,
    [⟨⟨97429396114, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨230943753748, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨1445028274, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨97429396123, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r132296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312126107410 417942208512 :=
  path (face J) hinv route12r132296 (by decide +kernel)

/-- Row (2,12), `t = 132539 + 177147z`: buyer `312699416338 + 417942208512z`. -/
def route12r132539 : Chain :=
  ⟨⟨312699416338, 417942208512⟩, 18,
    [⟨⟨263840132530, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨27452349307, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨28920993490, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨173525960980, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨231367948075, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r132539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312699416338 417942208512 :=
  path (face J) hinv route12r132539 (by decide +kernel)

/-- Row (2,12), `t = 132595 + 177147z`: buyer `312831536914 + 417942208512z`. -/
def route12r132595 : Chain :=
  ⟨⟨312831536914, 417942208512⟩, 18,
    [⟨⟨123587767666, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨7233303259, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1356244372, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨231465704788, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r132595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 312831536914 417942208512 :=
  path (face J) hinv route12r132595 (by decide +kernel)

/-- Row (2,12), `t = 132782 + 177147z`: buyer `313272725266 + 417942208512z`. -/
def route12r132782 : Chain :=
  ⟨⟨313272725266, 417942208512⟩, 18,
    [⟨⟨264323861938, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨73340482546, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨254654452, 339738624⟩, true, 22, 22⟩,
     ⟨⟨115896071188, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r132782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313272725266 417942208512 :=
  path (face J) hinv route12r132782 (by decide +kernel)

/-- Row (2,12), `t = 132868 + 177147z`: buyer `313475624722 + 417942208512z`. -/
def route12r132868 : Chain :=
  ⟨⟨313475624722, 417942208512⟩, 18,
    [⟨⟨264495058354, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨231942268747, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨65233763092, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨231942268756, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r132868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313475624722 417942208512 :=
  path (face J) hinv route12r132868 (by decide +kernel)

/-- Row (2,12), `t = 132886 + 177147z`: buyer `313518092050 + 417942208512z`. -/
def route12r132886 : Chain :=
  ⟨⟨313518092050, 417942208512⟩, 18,
    [⟨⟨231973690555, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r132886_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313518092050 417942208512 :=
  path (face J) hinv route12r132886 (by decide +kernel)

/-- Row (2,12), `t = 132976 + 177147z`: buyer `313730428690 + 417942208512z`. -/
def route12r132976 : Chain :=
  ⟨⟨313730428690, 417942208512⟩, 18,
    [⟨⟨116065399771, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨195860362123, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r132976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 313730428690 417942208512 :=
  path (face J) hinv route12r132976 (by decide +kernel)

/-- Row (2,12), `t = 133159 + 177147z`: buyer `314162179858 + 417942208512z`. -/
def route12r133159 : Chain :=
  ⟨⟨314162179858, 417942208512⟩, 18,
    [⟨⟨232450254514, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨861898987, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1939272715, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨232450254523, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r133159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314162179858 417942208512 :=
  path (face J) hinv route12r133159 (by decide +kernel)

/-- Row (2,12), `t = 133216 + 177147z`: buyer `314296659730 + 417942208512z`. -/
def route12r133216 : Chain :=
  ⟨⟨314296659730, 417942208512⟩, 18,
    [⟨⟨165555442162, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨116274878443, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r133216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314296659730 417942208512 :=
  path (face J) hinv route12r133216 (by decide +kernel)

/-- Row (2,12), `t = 133274 + 177147z`: buyer `314433498898 + 417942208512z`. -/
def route12r133274 : Chain :=
  ⟨⟨314433498898, 417942208512⟩, 18,
    [⟨⟨14540687803, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨55209174004, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨232651004914, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r133274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314433498898 417942208512 :=
  path (face J) hinv route12r133274 (by decide +kernel)

/-- Row (2,12), `t = 133284 + 177147z`: buyer `314457091858 + 417942208512z`. -/
def route12r133284 : Chain :=
  ⟨⟨314457091858, 417942208512⟩, 18,
    [⟨⟨279517414987, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨232668461467, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r133284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314457091858 417942208512 :=
  path (face J) hinv route12r133284 (by decide +kernel)

/-- Row (2,12), `t = 133387 + 177147z`: buyer `314700099346 + 417942208512z`. -/
def route12r133387 : Chain :=
  ⟨⟨314700099346, 417942208512⟩, 18,
    [⟨⟨93244473874, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨116424131986, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨124325965387, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨10914762331, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨116424131995, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r133387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314700099346 417942208512 :=
  path (face J) hinv route12r133387 (by decide +kernel)

/-- Row (2,12), `t = 133499 + 177147z`: buyer `314964340498 + 417942208512z`. -/
def route12r133499 : Chain :=
  ⟨⟨314964340498, 417942208512⟩, 18,
    [⟨⟨116521888699, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨65543562379, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨36868253842, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨221209523092, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r133499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314964340498 417942208512 :=
  path (face J) hinv route12r133499 (by decide +kernel)

/-- Row (2,12), `t = 133516 + 177147z`: buyer `315004448530 + 417942208512z`. -/
def route12r133516 : Chain :=
  ⟨⟨315004448530, 417942208512⟩, 18,
    [⟨⟨55309423060, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨43701272596, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨73745897419, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨233073453556, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r133516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 315004448530 417942208512 :=
  path (face J) hinv route12r133516 (by decide +kernel)

/-- Row (2,12), `t = 133595 + 177147z`: buyer `315190832914 + 417942208512z`. -/
def route12r133595 : Chain :=
  ⟨⟨315190832914, 417942208512⟩, 18,
    [⟨⟨265942265266, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨233211360340, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨87454260244, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨83013223483, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r133595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 315190832914 417942208512 :=
  path (face J) hinv route12r133595 (by decide +kernel)

/-- Row (2,12), `t = 133762 + 177147z`: buyer `315584835346 + 417942208512z`. -/
def route12r133762 : Chain :=
  ⟨⟨315584835346, 417942208512⟩, 18,
    [⟨⟨295527088603, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨116751442411, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r133762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 315584835346 417942208512 :=
  path (face J) hinv route12r133762 (by decide +kernel)

/-- Row (2,12), `t = 133966 + 177147z`: buyer `316066131730 + 417942208512z`. -/
def route12r133966 : Chain :=
  ⟨⟨316066131730, 417942208512⟩, 18,
    [⟨⟨197318530036, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨116929499275, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨73994448763, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r133966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316066131730 417942208512 :=
  path (face J) hinv route12r133966 (by decide +kernel)

/-- Row (2,12), `t = 133979 + 177147z`: buyer `316096802578 + 417942208512z`. -/
def route12r133979 : Chain :=
  ⟨⟨316096802578, 417942208512⟩, 18,
    [⟨⟨116940846034, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨116940845908, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨175411269172, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨131558451796, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r133979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316096802578 417942208512 :=
  path (face J) hinv route12r133979 (by decide +kernel)

/-- Row (2,12), `t = 134103 + 177147z`: buyer `316389355282 + 417942208512z`. -/
def route12r134103 : Chain :=
  ⟨⟨316389355282, 417942208512⟩, 18,
    [⟨⟨234098153371, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r134103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316389355282 417942208512 :=
  path (face J) hinv route12r134103 (by decide +kernel)

/-- Row (2,12), `t = 134353 + 177147z`: buyer `316979179282 + 417942208512z`. -/
def route12r134353 : Chain :=
  ⟨⟨316979179282, 417942208512⟩, 18,
    [⟨⟨234534567259, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r134353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316979179282 417942208512 :=
  path (face J) hinv route12r134353 (by decide +kernel)

/-- Row (2,12), `t = 134593 + 177147z`: buyer `317545410322 + 417942208512z`. -/
def route12r134593 : Chain :=
  ⟨⟨317545410322, 417942208512⟩, 18,
    [⟨⟨267928939954, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨111511145458, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨58738381147, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨234953524594, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r134593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317545410322 417942208512 :=
  path (face J) hinv route12r134593 (by decide +kernel)

/-- Row (2,12), `t = 134741 + 177147z`: buyer `317894586130 + 417942208512z`. -/
def route12r134741 : Chain :=
  ⟨⟨317894586130, 417942208512⟩, 18,
    [⟨⟨235211881618, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨132306683410, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r134741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317894586130 417942208512 :=
  path (face J) hinv route12r134741 (by decide +kernel)

/-- Row (2,12), `t = 134899 + 177147z`: buyer `318267354898 + 417942208512z`. -/
def route12r134899 : Chain :=
  ⟨⟨318267354898, 417942208512⟩, 18,
    [⟨⟨111764667835, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨235487695195, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r134899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 318267354898 417942208512 :=
  path (face J) hinv route12r134899 (by decide +kernel)

/-- Row (2,12), `t = 134978 + 177147z`: buyer `318453739282 + 417942208512z`. -/
def route12r134978 : Chain :=
  ⟨⟨318453739282, 417942208512⟩, 18,
    [⟨⟨235625601979, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨7863055291, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨198809101675, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r134978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 318453739282 417942208512 :=
  path (face J) hinv route12r134978 (by decide +kernel)

/-- Row (2,12), `t = 135187 + 177147z`: buyer `318946832146 + 417942208512z`. -/
def route12r135187 : Chain :=
  ⟨⟨318946832146, 417942208512⟩, 18,
    [⟨⟨235990443979, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨298675405684, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r135187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 318946832146 417942208512 :=
  path (face J) hinv route12r135187 (by decide +kernel)

/-- Row (2,12), `t = 135275 + 177147z`: buyer `319154450194 + 417942208512z`. -/
def route12r135275 : Chain :=
  ⟨⟨319154450194, 417942208512⟩, 18,
    [⟨⟨99623276020, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨118072030843, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r135275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 319154450194 417942208512 :=
  path (face J) hinv route12r135275 (by decide +kernel)

/-- Row (2,12), `t = 135445 + 177147z`: buyer `319555530514 + 417942208512z`. -/
def route12r135445 : Chain :=
  ⟨⟨319555530514, 417942208512⟩, 18,
    [⟨⟨84162773467, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨236440823131, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r135445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 319555530514 417942208512 :=
  path (face J) hinv route12r135445 (by decide +kernel)

/-- Row (2,12), `t = 135552 + 177147z`: buyer `319807975186 + 417942208512z`. -/
def route12r135552 : Chain :=
  ⟨⟨319807975186, 417942208512⟩, 18,
    [⟨⟨42114630475, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨9358806772, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨236627608276, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r135552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 319807975186 417942208512 :=
  path (face J) hinv route12r135552 (by decide +kernel)

/-- Row (2,12), `t = 135686 + 177147z`: buyer `320124120850 + 417942208512z`. -/
def route12r135686 : Chain :=
  ⟨⟨320124120850, 417942208512⟩, 18,
    [⟨⟨118430763058, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨224833401748, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r135686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320124120850 417942208512 :=
  path (face J) hinv route12r135686 (by decide +kernel)

/-- Row (2,12), `t = 135739 + 177147z`: buyer `320249163538 + 417942208512z`. -/
def route12r135739 : Chain :=
  ⟨⟨320249163538, 417942208512⟩, 18,
    [⟨⟨270210231730, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨133286650795, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨312743323, 408146688⟩, false, 8, 8⟩,
     ⟨⟨22214441746, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨118477022932, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r135739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320249163538 417942208512 :=
  path (face J) hinv route12r135739 (by decide +kernel)

/-- Row (2,12), `t = 135787 + 177147z`: buyer `320362409746 + 417942208512z`. -/
def route12r135787 : Chain :=
  ⟨⟨320362409746, 417942208512⟩, 18,
    [⟨⟨237037837330, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨112500379828, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r135787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320362409746 417942208512 :=
  path (face J) hinv route12r135787 (by decide +kernel)

/-- Row (2,12), `t = 135794 + 177147z`: buyer `320378924818 + 417942208512z`. -/
def route12r135794 : Chain :=
  ⟨⟨320378924818, 417942208512⟩, 18,
    [⟨⟨100005492754, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨94927088818, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨237050056891, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨88893771346, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r135794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320378924818 417942208512 :=
  path (face J) hinv route12r135794 (by decide +kernel)

/-- Row (2,12), `t = 135866 + 177147z`: buyer `320548794130 + 417942208512z`. -/
def route12r135866 : Chain :=
  ⟨⟨320548794130, 417942208512⟩, 18,
    [⟨⟨75043887787, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1389701620, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨118587872116, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨300175551154, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r135866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320548794130 417942208512 :=
  path (face J) hinv route12r135866 (by decide +kernel)

/-- Row (2,12), `t = 136004 + 177147z`: buyer `320874376978 + 417942208512z`. -/
def route12r136004 : Chain :=
  ⟨⟨320874376978, 417942208512⟩, 18,
    [⟨⟨59354161138, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨59354161147, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r136004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 320874376978 417942208512 :=
  path (face J) hinv route12r136004 (by decide +kernel)

/-- Row (2,12), `t = 136315 + 177147z`: buyer `321608118034 + 417942208512z`. -/
def route12r136315 : Chain :=
  ⟨⟨321608118034, 417942208512⟩, 18,
    [⟨⟨84703372651, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨237959543467, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r136315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321608118034 417942208512 :=
  path (face J) hinv route12r136315 (by decide +kernel)

/-- Row (2,12), `t = 136348 + 177147z`: buyer `321685974802 + 417942208512z`. -/
def route12r136348 : Chain :=
  ⟨⟨321685974802, 417942208512⟩, 18,
    [⟨⟨63542908603, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨44628215563, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨238017150100, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r136348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321685974802 417942208512 :=
  path (face J) hinv route12r136348 (by decide +kernel)

/-- Row (2,12), `t = 136389 + 177147z`: buyer `321782705938 + 417942208512z`. -/
def route12r136389 : Chain :=
  ⟨⟨321782705938, 417942208512⟩, 18,
    [⟨⟨286029071947, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨133924906324, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨28249784884, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨238088721979, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r136389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321782705938 417942208512 :=
  path (face J) hinv route12r136389 (by decide +kernel)

/-- Row (2,12), `t = 136432 + 177147z`: buyer `321884155666 + 417942208512z`. -/
def route12r136432 : Chain :=
  ⟨⟨321884155666, 417942208512⟩, 18,
    [⟨⟨56517382612, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨22327854859, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨59540946292, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r136432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 321884155666 417942208512 :=
  path (face J) hinv route12r136432 (by decide +kernel)

/-- Row (2,12), `t = 136529 + 177147z`: buyer `322113007378 + 417942208512z`. -/
def route12r136529 : Chain :=
  ⟨⟨322113007378, 417942208512⟩, 18,
    [⟨⟨271782849970, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨238333113748, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨14895819595, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨301640347099, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r136529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322113007378 417942208512 :=
  path (face J) hinv route12r136529 (by decide +kernel)

/-- Row (2,12), `t = 136537 + 177147z`: buyer `322131881746 + 417942208512z`. -/
def route12r136537 : Chain :=
  ⟨⟨322131881746, 417942208512⟩, 18,
    [⟨⟨238347079003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨56560879099, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r136537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322131881746 417942208512 :=
  path (face J) hinv route12r136537 (by decide +kernel)

/-- Row (2,12), `t = 136558 + 177147z`: buyer `322181426962 + 417942208512z`. -/
def route12r136558 : Chain :=
  ⟨⟨322181426962, 417942208512⟩, 18,
    [⟨⟨84854367595, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨89393901490, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨119191868884, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r136558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322181426962 417942208512 :=
  path (face J) hinv route12r136558 (by decide +kernel)

/-- Row (2,12), `t = 136621 + 177147z`: buyer `322330062610 + 417942208512z`. -/
def route12r136621 : Chain :=
  ⟨⟨322330062610, 417942208512⟩, 18,
    [⟨⟨75460901716, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨238493714068, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r136621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322330062610 417942208512 :=
  path (face J) hinv route12r136621 (by decide +kernel)

/-- Row (2,12), `t = 136787 + 177147z`: buyer `322721705746 + 417942208512z`. -/
def route12r136787 : Chain :=
  ⟨⟨322721705746, 417942208512⟩, 18,
    [⟨⟨169993326484, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨56664442162, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨238783492891, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r136787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 322721705746 417942208512 :=
  path (face J) hinv route12r136787 (by decide +kernel)

/-- Row (2,12), `t = 136918 + 177147z`: buyer `323030773522 + 417942208512z`. -/
def route12r136918 : Chain :=
  ⟨⟨323030773522, 417942208512⟩, 18,
    [⟨⟨272557215154, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨201666521611, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨29876521618, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨59753043442, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r136918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323030773522 417942208512 :=
  path (face J) hinv route12r136918 (by decide +kernel)

/-- Row (2,12), `t = 137201 + 177147z`: buyer `323698454290 + 417942208512z`. -/
def route12r137201 : Chain :=
  ⟨⟨323698454290, 417942208512⟩, 18,
    [⟨⟨7484568571, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨134722234315, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨75781256788, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r137201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323698454290 417942208512 :=
  path (face J) hinv route12r137201 (by decide +kernel)

/-- Row (2,12), `t = 137323 + 177147z`: buyer `323986288402 + 417942208512z`. -/
def route12r137323 : Chain :=
  ⟨⟨323986288402, 417942208512⟩, 18,
    [⟨⟨273363430834, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨151697283634, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨59929791067, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r137323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 323986288402 417942208512 :=
  path (face J) hinv route12r137323 (by decide +kernel)

/-- Row (2,12), `t = 137413 + 177147z`: buyer `324198625042 + 417942208512z`. -/
def route12r137413 : Chain :=
  ⟨⟨324198625042, 417942208512⟩, 18,
    [⟨⟨85385646100, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨119938136635, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r137413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324198625042 417942208512 :=
  path (face J) hinv route12r137413 (by decide +kernel)

/-- Row (2,12), `t = 137425 + 177147z`: buyer `324226936594 + 417942208512z`. -/
def route12r137425 : Chain :=
  ⟨⟨324226936594, 417942208512⟩, 18,
    [⟨⟨227714940379, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨269884373851, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨24016810123, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨239897221138, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r137425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324226936594 417942208512 :=
  path (face J) hinv route12r137425 (by decide +kernel)

/-- Row (2,12), `t = 137464 + 177147z`: buyer `324318949138 + 417942208512z`. -/
def route12r137464 : Chain :=
  ⟨⟨324318949138, 417942208512⟩, 18,
    [⟨⟨179973976267, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨42708668203, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨59991325426, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r137464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324318949138 417942208512 :=
  path (face J) hinv route12r137464 (by decide +kernel)

/-- Row (2,12), `t = 137698 + 177147z`: buyer `324871024402 + 417942208512z`. -/
def route12r137698 : Chain :=
  ⟨⟨324871024402, 417942208512⟩, 18,
    [⟨⟨128344108402, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨135210254068, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨15228329266, 19591041024⟩, true, 12, 12⟩,
     ⟨⟨228167303851, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨240373785106, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r137698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 324871024402 417942208512 :=
  path (face J) hinv route12r137698 (by decide +kernel)

/-- Row (2,12), `t = 137782 + 177147z`: buyer `325069205266 + 417942208512z`. -/
def route12r137782 : Chain :=
  ⟨⟨325069205266, 417942208512⟩, 18,
    [⟨⟨270585472690, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨76102164244, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨240520420171, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r137782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325069205266 417942208512 :=
  path (face J) hinv route12r137782 (by decide +kernel)

/-- Row (2,12), `t = 137838 + 177147z`: buyer `325201325842 + 417942208512z`. -/
def route12r137838 : Chain :=
  ⟨⟨325201325842, 417942208512⟩, 18,
    [⟨⟨289067845195, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨76133095003, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨15038636050, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨240618176884, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r137838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325201325842 417942208512 :=
  path (face J) hinv route12r137838 (by decide +kernel)

/-- Row (2,12), `t = 137869 + 177147z`: buyer `325274464018 + 417942208512z`. -/
def route12r137869 : Chain :=
  ⟨⟨325274464018, 417942208512⟩, 18,
    [⟨⟨228450652363, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨60168073051, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r137869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325274464018 417942208512 :=
  path (face J) hinv route12r137869 (by decide +kernel)

/-- Row (2,12), `t = 137959 + 177147z`: buyer `325486800658 + 417942208512z`. -/
def route12r137959 : Chain :=
  ⟨⟨325486800658, 417942208512⟩, 18,
    [⟨⟨192881067058, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨67733269012, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨48220266772, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨120414700603, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r137959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325486800658 417942208512 :=
  path (face J) hinv route12r137959 (by decide +kernel)

/-- Row (2,12), `t = 138232 + 177147z`: buyer `326130888466 + 417942208512z`. -/
def route12r138232 : Chain :=
  ⟨⟨326130888466, 417942208512⟩, 18,
    [⟨⟨275172937138, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨203601908107, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨120652982578, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨120652982587, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r138232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326130888466 417942208512 :=
  path (face J) hinv route12r138232 (by decide +kernel)

/-- Row (2,12), `t = 138281 + 177147z`: buyer `326246493970 + 417942208512z`. -/
def route12r138281 : Chain :=
  ⟨⟨326246493970, 417942208512⟩, 18,
    [⟨⟨30173937787, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6041601739, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨181043626699, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨203674080916, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨271565440084, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r138281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326246493970 417942208512 :=
  path (face J) hinv route12r138281 (by decide +kernel)

/-- Row (2,12), `t = 138328 + 177147z`: buyer `326357380882 + 417942208512z`. -/
def route12r138328 : Chain :=
  ⟨⟨326357380882, 417942208512⟩, 18,
    [⟨⟨275364040114, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨181105161076, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨241473548107, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r138328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326357380882 417942208512 :=
  path (face J) hinv route12r138328 (by decide +kernel)

/-- Row (2,12), `t = 138416 + 177147z`: buyer `326564998930 + 417942208512z`. -/
def route12r138416 : Chain :=
  ⟨⟨326564998930, 417942208512⟩, 18,
    [⟨⟨203872921138, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨43004444338, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨203872921300, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨120813582898, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r138416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326564998930 417942208512 :=
  path (face J) hinv route12r138416 (by decide +kernel)

/-- Row (2,12), `t = 138446 + 177147z`: buyer `326635777810 + 417942208512z`. -/
def route12r138446 : Chain :=
  ⟨⟨326635777810, 417942208512⟩, 18,
    [⟨⟨229406746555, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨19117228843, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨72585728434, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨6372409627, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨120839767732, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r138446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326635777810 417942208512 :=
  path (face J) hinv route12r138446 (by decide +kernel)

/-- Row (2,12), `t = 138463 + 177147z`: buyer `326675885842 + 417942208512z`. -/
def route12r138463 : Chain :=
  ⟨⟨326675885842, 417942208512⟩, 18,
    [⟨⟨241709211595, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9559788148, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨38239152562, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨271922863060, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r138463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326675885842 417942208512 :=
  path (face J) hinv route12r138463 (by decide +kernel)

/-- Row (2,12), `t = 138571 + 177147z`: buyer `326930689810 + 417942208512z`. -/
def route12r138571 : Chain :=
  ⟨⟨326930689810, 417942208512⟩, 18,
    [⟨⟨96868352530, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨120948871195, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨136067480155, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨30237217723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨306151830235, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r138571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 326930689810 417942208512 :=
  path (face J) hinv route12r138571 (by decide +kernel)

/-- Row (2,12), `t = 138619 + 177147z`: buyer `327043936018 + 417942208512z`. -/
def route12r138619 : Chain :=
  ⟨⟨327043936018, 417942208512⟩, 18,
    [⟨⟨60495383467, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30247691698, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨19141117426, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨241981533874, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r138619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327043936018 417942208512 :=
  path (face J) hinv route12r138619 (by decide +kernel)

/-- Row (2,12), `t = 138630 + 177147z`: buyer `327069888274 + 417942208512z`. -/
def route12r138630 : Chain :=
  ⟨⟨327069888274, 417942208512⟩, 18,
    [⟨⟨76570545403, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨121000368043, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r138630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327069888274 417942208512 :=
  path (face J) hinv route12r138630 (by decide +kernel)

/-- Row (2,12), `t = 138652 + 177147z`: buyer `327121792786 + 417942208512z`. -/
def route12r138652 : Chain :=
  ⟨⟨327121792786, 417942208512⟩, 18,
    [⟨⟨30254892562, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7179627826, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨242039140507, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r138652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327121792786 417942208512 :=
  path (face J) hinv route12r138652 (by decide +kernel)

/-- Row (2,12), `t = 138719 + 177147z`: buyer `327279865618 + 417942208512z`. -/
def route12r138719 : Chain :=
  ⟨⟨327279865618, 417942208512⟩, 18,
    [⟨⟨172394332507, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨90808537204, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨121078049716, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r138719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327279865618 417942208512 :=
  path (face J) hinv route12r138719 (by decide +kernel)

/-- Row (2,12), `t = 138907 + 177147z`: buyer `327723413266 + 417942208512z`. -/
def route12r138907 : Chain :=
  ⟨⟨327723413266, 417942208512⟩, 18,
    [⟨⟨172627970770, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨60621070555, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨242484282676, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r138907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327723413266 417942208512 :=
  path (face J) hinv route12r138907 (by decide +kernel)

/-- Row (2,12), `t = 138953 + 177147z`: buyer `327831940882 + 417942208512z`. -/
def route12r138953 : Chain :=
  ⟨⟨327831940882, 417942208512⟩, 18,
    [⟨⟨242564582827, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨76748950036, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨136442577844, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r138953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 327831940882 417942208512 :=
  path (face J) hinv route12r138953 (by decide +kernel)

/-- Row (2,12), `t = 139073 + 177147z`: buyer `328115056402 + 417942208512z`. -/
def route12r139073 : Chain :=
  ⟨⟨328115056402, 417942208512⟩, 18,
    [⟨⟨204840614386, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨242774061499, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r139073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328115056402 417942208512 :=
  path (face J) hinv route12r139073 (by decide +kernel)

/-- Row (2,12), `t = 139087 + 177147z`: buyer `328148086546 + 417942208512z`. -/
def route12r139087 : Chain :=
  ⟨⟨328148086546, 417942208512⟩, 18,
    [⟨⟨15174906292, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨121399250356, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨68287078315, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r139087_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328148086546 417942208512 :=
  path (face J) hinv route12r139087 (by decide +kernel)

/-- Row (2,12), `t = 139116 + 177147z`: buyer `328216506130 + 417942208512z`. -/
def route12r139116 : Chain :=
  ⟨⟨328216506130, 417942208512⟩, 18,
    [⟨⟨291748005451, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨136602632395, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨121424562388, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨60712281172, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r139116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328216506130 417942208512 :=
  path (face J) hinv route12r139116 (by decide +kernel)

/-- Row (2,12), `t = 139180 + 177147z`: buyer `328367501074 + 417942208512z`. -/
def route12r139180 : Chain :=
  ⟨⟨328367501074, 417942208512⟩, 18,
    [⟨⟨51249553588, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨242960846644, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r139180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328367501074 417942208512 :=
  path (face J) hinv route12r139180 (by decide +kernel)

/-- Row (2,12), `t = 139198 + 177147z`: buyer `328409968402 + 417942208512z`. -/
def route12r139198 : Chain :=
  ⟨⟨328409968402, 417942208512⟩, 18,
    [⟨⟨242992268443, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r139198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328409968402 417942208512 :=
  path (face J) hinv route12r139198 (by decide +kernel)

/-- Row (2,12), `t = 139278 + 177147z`: buyer `328598712082 + 417942208512z`. -/
def route12r139278 : Chain :=
  ⟨⟨328598712082, 417942208512⟩, 18,
    [⟨⟨292087744075, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨121565960443, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r139278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328598712082 417942208512 :=
  path (face J) hinv route12r139278 (by decide +kernel)

/-- Row (2,12), `t = 139301 + 177147z`: buyer `328652975890 + 417942208512z`. -/
def route12r139301 : Chain :=
  ⟨⟨328652975890, 417942208512⟩, 18,
    [⟨⟨121586035483, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r139301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328652975890 417942208512 :=
  path (face J) hinv route12r139301 (by decide +kernel)

/-- Row (2,12), `t = 139327 + 177147z`: buyer `328714317586 + 417942208512z`. -/
def route12r139327 : Chain :=
  ⟨⟨328714317586, 417942208512⟩, 18,
    [⟨⟨230866571467, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨25651841275, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨30402182251, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r139327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328714317586 417942208512 :=
  path (face J) hinv route12r139327 (by decide +kernel)

/-- Row (2,12), `t = 139375 + 177147z`: buyer `328827563794 + 417942208512z`. -/
def route12r139375 : Chain :=
  ⟨⟨328827563794, 417942208512⟩, 18,
    [⟨⟨182475937099, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨45618984244, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨15206328091, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r139375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328827563794 417942208512 :=
  path (face J) hinv route12r139375 (by decide +kernel)

/-- Row (2,12), `t = 139382 + 177147z`: buyer `328844078866 + 417942208512z`. -/
def route12r139382 : Chain :=
  ⟨⟨328844078866, 417942208512⟩, 18,
    [⟨⟨259827420340, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨136863826354, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨76985902324, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨30414183634, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨91242550900, 115964116992⟩, false, 32, 32⟩], 18⟩

theorem row12r139382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 328844078866 417942208512 :=
  path (face J) hinv route12r139382 (by decide +kernel)

/-- Row (2,12), `t = 139471 + 177147z`: buyer `329054056210 + 417942208512z`. -/
def route12r139471 : Chain :=
  ⟨⟨329054056210, 417942208512⟩, 18,
    [⟨⟨277639359922, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨136951218226, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨243468832411, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r139471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329054056210 417942208512 :=
  path (face J) hinv route12r139471 (by decide +kernel)

/-- Row (2,12), `t = 139561 + 177147z`: buyer `329266392850 + 417942208512z`. -/
def route12r139561 : Chain :=
  ⟨⟨329266392850, 417942208512⟩, 18,
    [⟨⟨130080550258, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨1070621812, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨121812970708, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨308339082100, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r139561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329266392850 417942208512 :=
  path (face J) hinv route12r139561 (by decide +kernel)

/-- Row (2,12), `t = 139601 + 177147z`: buyer `329360764690 + 417942208512z`. -/
def route12r139601 : Chain :=
  ⟨⟨329360764690, 417942208512⟩, 18,
    [⟨⟨274157738587, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨15230985364, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨535464370, 679477248⟩, true, 23, 23⟩,
     ⟨⟨243695767636, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r139601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329360764690 417942208512 :=
  path (face J) hinv route12r139601 (by decide +kernel)

/-- Row (2,12), `t = 139744 + 177147z`: buyer `329698144018 + 417942208512z`. -/
def route12r139744 : Chain :=
  ⟨⟨329698144018, 417942208512⟩, 18,
    [⟨⟨154371696139, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨30493174546, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨243945396379, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r139744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329698144018 417942208512 :=
  path (face J) hinv route12r139744 (by decide +kernel)

/-- Row (2,12), `t = 139795 + 177147z`: buyer `329818468114 + 417942208512z`. -/
def route12r139795 : Chain :=
  ⟨⟨329818468114, 417942208512⟩, 18,
    [⟨⟨10858221172, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨57910512916, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨244034424811, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r139795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 329818468114 417942208512 :=
  path (face J) hinv route12r139795 (by decide +kernel)

/-- Row (2,12), `t = 139925 + 177147z`: buyer `330125176594 + 417942208512z`. -/
def route12r139925 : Chain :=
  ⟨⟨330125176594, 417942208512⟩, 18,
    [⟨⟨30532670002, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨309143283796, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r139925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330125176594 417942208512 :=
  path (face J) hinv route12r139925 (by decide +kernel)

/-- Row (2,12), `t = 139949 + 177147z`: buyer `330181799698 + 417942208512z`. -/
def route12r139949 : Chain :=
  ⟨⟨330181799698, 417942208512⟩, 18,
    [⟨⟨122151627883, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨309196307890, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨73373733298, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨274841162740, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r139949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330181799698 417942208512 :=
  path (face J) hinv route12r139949 (by decide +kernel)

/-- Row (2,12), `t = 140212 + 177147z`: buyer `330802294546 + 417942208512z`. -/
def route12r140212 : Chain :=
  ⟨⟨330802294546, 417942208512⟩, 18,
    [⟨⟨15297647698, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨58083256180, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨309777365899, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r140212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 330802294546 417942208512 :=
  path (face J) hinv route12r140212 (by decide +kernel)

/-- Row (2,12), `t = 140512 + 177147z`: buyer `331510083346 + 417942208512z`. -/
def route12r140512 : Chain :=
  ⟨⟨331510083346, 417942208512⟩, 18,
    [⟨⟨245286059851, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨275946817330, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r140512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331510083346 417942208512 :=
  path (face J) hinv route12r140512 (by decide +kernel)

/-- Row (2,12), `t = 140522 + 177147z`: buyer `331533676306 + 417942208512z`. -/
def route12r140522 : Chain :=
  ⟨⟨331533676306, 417942208512⟩, 18,
    [⟨⟨279731539378, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨245303516395, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨73674150283, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨6139512523, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨245303516404, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r140522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331533676306 417942208512 :=
  path (face J) hinv route12r140522 (by decide +kernel)

/-- Row (2,12), `t = 140614 + 177147z`: buyer `331750731538 + 417942208512z`. -/
def route12r140614 : Chain :=
  ⟨⟨331750731538, 417942208512⟩, 18,
    [⟨⟨245464116715, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r140614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331750731538 417942208512 :=
  path (face J) hinv route12r140614 (by decide +kernel)

/-- Row (2,12), `t = 140625 + 177147z`: buyer `331776683794 + 417942208512z`. -/
def route12r140625 : Chain :=
  ⟨⟨331776683794, 417942208512⟩, 18,
    [⟨⟨7671353716, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨30685413844, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨69042183211, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨233017369138, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r140625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331776683794 417942208512 :=
  path (face J) hinv route12r140625 (by decide +kernel)

/-- Row (2,12), `t = 140655 + 177147z`: buyer `331847462674 + 417942208512z`. -/
def route12r140655 : Chain :=
  ⟨⟨331847462674, 417942208512⟩, 18,
    [⟨⟨294975522379, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨455209138, 573308928⟩, true, 18, 18⟩,
     ⟨⟨43700077396, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨245535688594, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r140655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 331847462674 417942208512 :=
  path (face J) hinv route12r140655 (by decide +kernel)

/-- Row (2,12), `t = 140725 + 177147z`: buyer `332012613394 + 417942208512z`. -/
def route12r140725 : Chain :=
  ⟨⟨332012613394, 417942208512⟩, 18,
    [⟨⟨116591535019, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨310910759794, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨15353617780, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r140725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332012613394 417942208512 :=
  path (face J) hinv route12r140725 (by decide +kernel)

/-- Row (2,12), `t = 140727 + 177147z`: buyer `332017331986 + 417942208512z`. -/
def route12r140727 : Chain :=
  ⟨⟨332017331986, 417942208512⟩, 18,
    [⟨⟨295126517323, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨122830687819, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨310915178740, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r140727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332017331986 417942208512 :=
  path (face J) hinv route12r140727 (by decide +kernel)

/-- Row (2,12), `t = 140857 + 177147z`: buyer `332324040466 + 417942208512z`. -/
def route12r140857 : Chain :=
  ⟨⟨332324040466, 417942208512⟩, 18,
    [⟨⟨32822127451, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨122944155499, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨43762836628, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨122944155508, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r140857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332324040466 417942208512 :=
  path (face J) hinv route12r140857 (by decide +kernel)

/-- Row (2,12), `t = 140887 + 177147z`: buyer `332394819346 + 417942208512z`. -/
def route12r140887 : Chain :=
  ⟨⟨332394819346, 417942208512⟩, 18,
    [⟨⟨245940680683, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r140887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332394819346 417942208512 :=
  path (face J) hinv route12r140887 (by decide +kernel)

/-- Row (2,12), `t = 140903 + 177147z`: buyer `332432568082 + 417942208512z`. -/
def route12r140903 : Chain :=
  ⟨⟨332432568082, 417942208512⟩, 18,
    [⟨⟨122984305579, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨34589335915, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨311304023515, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r140903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332432568082 417942208512 :=
  path (face J) hinv route12r140903 (by decide +kernel)

/-- Row (2,12), `t = 140967 + 177147z`: buyer `332583563026 + 417942208512z`. -/
def route12r140967 : Chain :=
  ⟨⟨332583563026, 417942208512⟩, 18,
    [⟨⟨69210093691, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨184560249844, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨61520083282, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r140967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332583563026 417942208512 :=
  path (face J) hinv route12r140967 (by decide +kernel)

/-- Row (2,12), `t = 141053 + 177147z`: buyer `332786462482 + 417942208512z`. -/
def route12r141053 : Chain :=
  ⟨⟨332786462482, 417942208512⟩, 18,
    [⟨⟨61557614875, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8216949691, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨246230459506, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r141053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332786462482 417942208512 :=
  path (face J) hinv route12r141053 (by decide +kernel)

/-- Row (2,12), `t = 141076 + 177147z`: buyer `332840726290 + 417942208512z`. -/
def route12r141076 : Chain :=
  ⟨⟨332840726290, 417942208512⟩, 18,
    [⟨⟨138527217883, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨25973853355, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨21915438868, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨61567652395, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r141076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332840726290 417942208512 :=
  path (face J) hinv route12r141076 (by decide +kernel)

/-- Row (2,12), `t = 141160 + 177147z`: buyer `333038907154 + 417942208512z`. -/
def route12r141160 : Chain :=
  ⟨⟨333038907154, 417942208512⟩, 18,
    [⟨⟨246417244651, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r141160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333038907154 417942208512 :=
  path (face J) hinv route12r141160 (by decide +kernel)

/-- Row (2,12), `t = 141271 + 177147z`: buyer `333300789010 + 417942208512z`. -/
def route12r141271 : Chain :=
  ⟨⟨333300789010, 417942208512⟩, 18,
    [⟨⟨281222540722, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨156058531291, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨312117062644, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨9258355252, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨15413188276, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r141271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333300789010 417942208512 :=
  path (face J) hinv route12r141271 (by decide +kernel)

/-- Row (2,12), `t = 141314 + 177147z`: buyer `333402238738 + 417942208512z`. -/
def route12r141314 : Chain :=
  ⟨⟨333402238738, 417942208512⟩, 18,
    [⟨⟨7317470260, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨46253639179, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨123343037803, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r141314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333402238738 417942208512 :=
  path (face J) hinv route12r141314 (by decide +kernel)

/-- Row (2,12), `t = 141466 + 177147z`: buyer `333760851730 + 417942208512z`. -/
def route12r141466 : Chain :=
  ⟨⟨333760851730, 417942208512⟩, 18,
    [⟨⟨131856138955, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨65928069451, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨246951415252, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r141466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333760851730 417942208512 :=
  path (face J) hinv route12r141466 (by decide +kernel)

/-- Row (2,12), `t = 141587 + 177147z`: buyer `334046326546 + 417942208512z`. -/
def route12r141587 : Chain :=
  ⟨⟨334046326546, 417942208512⟩, 18,
    [⟨⟨78203803924, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨185371979698, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨123581319787, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r141587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334046326546 417942208512 :=
  path (face J) hinv route12r141587 (by decide +kernel)

/-- Row (2,12), `t = 141614 + 177147z`: buyer `334110027538 + 417942208512z`. -/
def route12r141614 : Chain :=
  ⟨⟨334110027538, 417942208512⟩, 18,
    [⟨⟨247209772276, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨19554679252, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨87996056635, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r141614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334110027538 417942208512 :=
  path (face J) hinv route12r141614 (by decide +kernel)

/-- Row (2,12), `t = 141739 + 177147z`: buyer `334404939538 + 417942208512z`. -/
def route12r141739 : Chain :=
  ⟨⟨334404939538, 417942208512⟩, 18,
    [⟨⟨11009216116, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨247427979220, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r141739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334404939538 417942208512 :=
  path (face J) hinv route12r141739 (by decide +kernel)

/-- Row (2,12), `t = 141800 + 177147z`: buyer `334548856594 + 417942208512z`. -/
def route12r141800 : Chain :=
  ⟨⟨334548856594, 417942208512⟩, 18,
    [⟨⟨61883616043, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨46412712370, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨61883616052, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r141800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334548856594 417942208512 :=
  path (face J) hinv route12r141800 (by decide +kernel)

/-- Row (2,12), `t = 141895 + 177147z`: buyer `334772989714 + 417942208512z`. -/
def route12r141895 : Chain :=
  ⟨⟨334772989714, 417942208512⟩, 18,
    [⟨⟨139331419579, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨61925075371, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r141895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 334772989714 417942208512 :=
  path (face J) hinv route12r141895 (by decide +kernel)

/-- Row (2,12), `t = 142020 + 177147z`: buyer `335067901714 + 417942208512z`. -/
def route12r142020 : Chain :=
  ⟨⟨335067901714, 417942208512⟩, 18,
    [⟨⟨92969440660, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨30989813554, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨117664448338, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r142020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335067901714 417942208512 :=
  path (face J) hinv route12r142020 (by decide +kernel)

/-- Row (2,12), `t = 142073 + 177147z`: buyer `335192944402 + 417942208512z`. -/
def route12r142073 : Chain :=
  ⟨⟨335192944402, 417942208512⟩, 18,
    [⟨⟨282819046834, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨34876550836, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨62002757044, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r142073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335192944402 417942208512 :=
  path (face J) hinv route12r142073 (by decide +kernel)

/-- Row (2,12), `t = 142183 + 177147z`: buyer `335452466962 + 417942208512z`. -/
def route12r142183 : Chain :=
  ⟨⟨335452466962, 417942208512⟩, 18,
    [⟨⟨69807107890, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨248203050283, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r142183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335452466962 417942208512 :=
  path (face J) hinv route12r142183 (by decide +kernel)

/-- Row (2,12), `t = 142291 + 177147z`: buyer `335707270930 + 417942208512z`. -/
def route12r142291 : Chain :=
  ⟨⟨335707270930, 417942208512⟩, 18,
    [⟨⟨283253009842, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨124195790539, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r142291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335707270930 417942208512 :=
  path (face J) hinv route12r142291 (by decide +kernel)

/-- Row (2,12), `t = 142331 + 177147z`: buyer `335801642770 + 417942208512z`. -/
def route12r142331 : Chain :=
  ⟨⟨335801642770, 417942208512⟩, 18,
    [⟨⟨248461407307, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨314458968628, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r142331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 335801642770 417942208512 :=
  path (face J) hinv route12r142331 (by decide +kernel)

/-- Row (2,12), `t = 142668 + 177147z`: buyer `336596725522 + 417942208512z`. -/
def route12r142668 : Chain :=
  ⟨⟨336596725522, 417942208512⟩, 18,
    [⟨⟨29550329812, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨249049693234, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r142668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336596725522 417942208512 :=
  path (face J) hinv route12r142668 (by decide +kernel)

/-- Row (2,12), `t = 142679 + 177147z`: buyer `336622677778 + 417942208512z`. -/
def route12r142679 : Chain :=
  ⟨⟨336622677778, 417942208512⟩, 18,
    [⟨⟨59105216395, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨124534447723, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r142679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336622677778 417942208512 :=
  path (face J) hinv route12r142679 (by decide +kernel)

/-- Row (2,12), `t = 142729 + 177147z`: buyer `336740642578 + 417942208512z`. -/
def route12r142729 : Chain :=
  ⟨⟨336740642578, 417942208512⟩, 18,
    [⟨⟨78834572011, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨249156178219, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r142729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336740642578 417942208512 :=
  path (face J) hinv route12r142729 (by decide +kernel)

/-- Row (2,12), `t = 142745 + 177147z`: buyer `336778391314 + 417942208512z`. -/
def route12r142745 : Chain :=
  ⟨⟨336778391314, 417942208512⟩, 18,
    [⟨⟨284156767666, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨29566278523, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨115493275, 143327232⟩, true, 16, 16⟩,
     ⟨⟨124592054356, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r142745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336778391314 417942208512 :=
  path (face J) hinv route12r142745 (by decide +kernel)

/-- Row (2,12), `t = 143165 + 177147z`: buyer `337769295634 + 417942208512z`. -/
def route12r143165 : Chain :=
  ⟨⟨337769295634, 417942208512⟩, 18,
    [⟨⟨158150781298, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨62479321003, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨140578472242, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨62479321012, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r143165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 337769295634 417942208512 :=
  path (face J) hinv route12r143165 (by decide +kernel)

/-- Row (2,12), `t = 143191 + 177147z`: buyer `337830637330 + 417942208512z`. -/
def route12r143191 : Chain :=
  ⟨⟨337830637330, 417942208512⟩, 18,
    [⟨⟨177951940651, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨62490667771, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r143191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 337830637330 417942208512 :=
  path (face J) hinv route12r143191 (by decide +kernel)

/-- Row (2,12), `t = 143206 + 177147z`: buyer `337866026770 + 417942208512z`. -/
def route12r143206 : Chain :=
  ⟨⟨337866026770, 417942208512⟩, 18,
    [⟨⟨33369484123, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨26366012146, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨93745820980, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨249988855924, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r143206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 337866026770 417942208512 :=
  path (face J) hinv route12r143206 (by decide +kernel)

/-- Row (2,12), `t = 143600 + 177147z`: buyer `338795589394 + 417942208512z`. -/
def route12r143600 : Chain :=
  ⟨⟨338795589394, 417942208512⟩, 18,
    [⟨⟨158631313915, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨125338322107, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r143600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338795589394 417942208512 :=
  path (face J) hinv route12r143600 (by decide +kernel)

/-- Row (2,12), `t = 143642 + 177147z`: buyer `338894679826 + 417942208512z`. -/
def route12r143642 : Chain :=
  ⟨⟨338894679826, 417942208512⟩, 18,
    [⟨⟨250749961714, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨158677710139, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨317355420340, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r143642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 338894679826 417942208512 :=
  path (face J) hinv route12r143642 (by decide +kernel)

/-- Row (2,12), `t = 143740 + 177147z`: buyer `339125890834 + 417942208512z`. -/
def route12r143740 : Chain :=
  ⟨⟨339125890834, 417942208512⟩, 18,
    [⟨⟨105857312059, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨26464328011, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨62730258994, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨282286165492, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r143740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 339125890834 417942208512 :=
  path (face J) hinv route12r143740 (by decide +kernel)

/-- Row (2,12), `t = 143762 + 177147z`: buyer `339177795346 + 417942208512z`. -/
def route12r143762 : Chain :=
  ⟨⟨339177795346, 417942208512⟩, 18,
    [⟨⟨250959440395, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨301491373618, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨75372843403, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨188219580274, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨79405135444, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r143762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 339177795346 417942208512 :=
  path (face J) hinv route12r143762 (by decide +kernel)

/-- Row (2,12), `t = 143895 + 177147z`: buyer `339491581714 + 417942208512z`. -/
def route12r143895 : Chain :=
  ⟨⟨339491581714, 417942208512⟩, 18,
    [⟨⟨301770294859, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨251191612603, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r143895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 339491581714 417942208512 :=
  path (face J) hinv route12r143895 (by decide +kernel)

/-- Row (2,12), `t = 144010 + 177147z`: buyer `339762900754 + 417942208512z`. -/
def route12r144010 : Chain :=
  ⟨⟨339762900754, 417942208512⟩, 18,
    [⟨⟨62848090747, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨251392362994, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r144010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 339762900754 417942208512 :=
  path (face J) hinv route12r144010 (by decide +kernel)

/-- Row (2,12), `t = 144020 + 177147z`: buyer `339786493714 + 417942208512z`. -/
def route12r144020 : Chain :=
  ⟨⟨339786493714, 417942208512⟩, 18,
    [⟨⟨251409819547, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨282836046484, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨178982186059, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨89491093012, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨159095276434, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r144020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 339786493714 417942208512 :=
  path (face J) hinv route12r144020 (by decide +kernel)

/-- Row (2,12), `t = 144117 + 177147z`: buyer `340015345426 + 417942208512z`. -/
def route12r144117 : Chain :=
  ⟨⟨340015345426, 417942208512⟩, 18,
    [⟨⟨59700911131, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨251579148139, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r144117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340015345426 417942208512 :=
  path (face J) hinv route12r144117 (by decide +kernel)

/-- Row (2,12), `t = 144242 + 177147z`: buyer `340310257426 + 417942208512z`. -/
def route12r144242 : Chain :=
  ⟨⟨340310257426, 417942208512⟩, 18,
    [⟨⟨106227009172, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨251797355083, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r144242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340310257426 417942208512 :=
  path (face J) hinv route12r144242 (by decide +kernel)

/-- Row (2,12), `t = 144270 + 177147z`: buyer `340376317714 + 417942208512z`. -/
def route12r144270 : Chain :=
  ⟨⟨340376317714, 417942208512⟩, 18,
    [⟨⟨251846233435, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨239057166898, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r144270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340376317714 417942208512 :=
  path (face J) hinv route12r144270 (by decide +kernel)

/-- Row (2,12), `t = 144283 + 177147z`: buyer `340406988562 + 417942208512z`. -/
def route12r144283 : Chain :=
  ⟨⟨340406988562, 417942208512⟩, 18,
    [⟨⟨62967231739, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨251868926962, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r144283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340406988562 417942208512 :=
  path (face J) hinv route12r144283 (by decide +kernel)

/-- Row (2,12), `t = 144329 + 177147z`: buyer `340515516178 + 417942208512z`. -/
def route12r144329 : Chain :=
  ⟨⟨340515516178, 417942208512⟩, 18,
    [⟨⟨62987306779, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r144329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340515516178 417942208512 :=
  path (face J) hinv route12r144329 (by decide +kernel)

/-- Row (2,12), `t = 144360 + 177147z`: buyer `340588654354 + 417942208512z`. -/
def route12r144360 : Chain :=
  ⟨⟨340588654354, 417942208512⟩, 18,
    [⟨⟨26578477522, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨126001671211, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨126001671220, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r144360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340588654354 417942208512 :=
  path (face J) hinv route12r144360 (by decide +kernel)

/-- Row (2,12), `t = 144515 + 177147z`: buyer `340954345234 + 417942208512z`. -/
def route12r144515 : Chain :=
  ⟨⟨340954345234, 417942208512⟩, 18,
    [⟨⟨287680228786, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨89798675284, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨47301359851, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨252273919051, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r144515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 340954345234 417942208512 :=
  path (face J) hinv route12r144515 (by decide +kernel)

/-- Row (2,12), `t = 144696 + 177147z`: buyer `341381377810 + 417942208512z`. -/
def route12r144696 : Chain :=
  ⟨⟨341381377810, 417942208512⟩, 18,
    [⟨⟨303450113611, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨7893433810, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨252589882708, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r144696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 341381377810 417942208512 :=
  path (face J) hinv route12r144696 (by decide +kernel)

/-- Row (2,12), `t = 144737 + 177147z`: buyer `341478108946 + 417942208512z`. -/
def route12r144737 : Chain :=
  ⟨⟨341478108946, 417942208512⟩, 18,
    [⟨⟨63165363643, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15791340907, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨319774653460, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r144737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 341478108946 417942208512 :=
  path (face J) hinv route12r144737 (by decide +kernel)

/-- Row (2,12), `t = 144883 + 177147z`: buyer `341822566162 + 417942208512z`. -/
def route12r144883 : Chain :=
  ⟨⟨341822566162, 417942208512⟩, 18,
    [⟨⟨288412790194, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨80024304466, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨333811099, 408146688⟩, false, 8, 8⟩,
     ⟨⟨63229079899, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨126458160148, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r144883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 341822566162 417942208512 :=
  path (face J) hinv route12r144883 (by decide +kernel)

/-- Row (2,12), `t = 144936 + 177147z`: buyer `341947608850 + 417942208512z`. -/
def route12r144936 : Chain :=
  ⟨⟨341947608850, 417942208512⟩, 18,
    [⟨⟨253008840043, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨120080367442, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r144936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 341947608850 417942208512 :=
  path (face J) hinv route12r144936 (by decide +kernel)

/-- Row (2,12), `t = 145018 + 177147z`: buyer `342141071122 + 417942208512z`. -/
def route12r145018 : Chain :=
  ⟨⟨342141071122, 417942208512⟩, 18,
    [⟨⟨288681528754, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨240296609611, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨253151983819, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨26699623291, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r145018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 342141071122 417942208512 :=
  path (face J) hinv route12r145018 (by decide +kernel)

/-- Row (2,12), `t = 145260 + 177147z`: buyer `342712020754 + 417942208512z`. -/
def route12r145260 : Chain :=
  ⟨⟨342712020754, 417942208512⟩, 18,
    [⟨⟨63393608107, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨180523204372, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨120348802900, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨253574432443, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r145260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 342712020754 417942208512 :=
  path (face J) hinv route12r145260 (by decide +kernel)

/-- Row (2,12), `t = 145418 + 177147z`: buyer `343084789522 + 417942208512z`. -/
def route12r145418 : Chain :=
  ⟨⟨343084789522, 417942208512⟩, 18,
    [⟨⟨107093072530, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨63462561490, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1588355506, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨107093072539, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r145418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 343084789522 417942208512 :=
  path (face J) hinv route12r145418 (by decide +kernel)

/-- Row (2,12), `t = 145477 + 177147z`: buyer `343223987986 + 417942208512z`. -/
def route12r145477 : Chain :=
  ⟨⟨343223987986, 417942208512⟩, 18,
    [⟨⟨142848697330, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨253953239698, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r145477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 343223987986 417942208512 :=
  path (face J) hinv route12r145477 (by decide +kernel)

/-- Row (2,12), `t = 145829 + 177147z`: buyer `344054460178 + 417942208512z`. -/
def route12r145829 : Chain :=
  ⟨⟨344054460178, 417942208512⟩, 18,
    [⟨⟨290295950770, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨63641927611, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨66368530, 80621568⟩, false, 12, 12⟩,
     ⟨⟨95462891380, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨322187258548, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r145829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344054460178 417942208512 :=
  path (face J) hinv route12r145829 (by decide +kernel)

/-- Row (2,12), `t = 145853 + 177147z`: buyer `344111083282 + 417942208512z`. -/
def route12r145853 : Chain :=
  ⟨⟨344111083282, 417942208512⟩, 18,
    [⟨⟨290343726514, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨127304803090, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨76469129650, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨214826854834, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨107413427611, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r145853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344111083282 417942208512 :=
  path (face J) hinv route12r145853 (by decide +kernel)

/-- Row (2,12), `t = 145988 + 177147z`: buyer `344429588242 + 417942208512z`. -/
def route12r145988 : Chain :=
  ⟨⟨344429588242, 417942208512⟩, 18,
    [⟨⟨127422634843, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨76539908530, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨191133951796, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨90713965627, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r145988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344429588242 417942208512 :=
  path (face J) hinv route12r145988 (by decide +kernel)

/-- Row (2,12), `t = 146080 + 177147z`: buyer `344646643474 + 417942208512z`. -/
def route12r146080 : Chain :=
  ⟨⟨344646643474, 417942208512⟩, 18,
    [⟨⟨127502934994, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨336568987, 408146688⟩, false, 8, 8⟩,
     ⟨⟨45385566130, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨143440801876, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r146080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344646643474 417942208512 :=
  path (face J) hinv route12r146080 (by decide +kernel)

/-- Row (2,12), `t = 146122 + 177147z`: buyer `344745733906 + 417942208512z`. -/
def route12r146122 : Chain :=
  ⟨⟨344745733906, 417942208512⟩, 18,
    [⟨⟨136195845490, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨80708649076, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨53805766420, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨63769796884, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨322834596724, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r146122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 344745733906 417942208512 :=
  path (face J) hinv route12r146122 (by decide +kernel)

/-- Row (2,12), `t = 146296 + 177147z`: buyer `345156251410 + 417942208512z`. -/
def route12r146296 : Chain :=
  ⟨⟨345156251410, 417942208512⟩, 18,
    [⟨⟨291225587122, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨95768599348, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨631287154, 764411904⟩, false, 20, 20⟩,
     ⟨⟨26934918580, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨31922866450, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r146296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 345156251410 417942208512 :=
  path (face J) hinv route12r146296 (by decide +kernel)

/-- Row (2,12), `t = 146360 + 177147z`: buyer `345307246354 + 417942208512z`. -/
def route12r146360 : Chain :=
  ⟨⟨345307246354, 417942208512⟩, 18,
    [⟨⟨127747326763, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5684069899, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨215573613940, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r146360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 345307246354 417942208512 :=
  path (face J) hinv route12r146360 (by decide +kernel)

/-- Row (2,12), `t = 146528 + 177147z`: buyer `345703608082 + 417942208512z`. -/
def route12r146528 : Chain :=
  ⟨⟨345703608082, 417942208512⟩, 18,
    [⟨⟨68287132459, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨255787923691, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r146528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 345703608082 417942208512 :=
  path (face J) hinv route12r146528 (by decide +kernel)

/-- Row (2,12), `t = 146692 + 177147z`: buyer `346090532626 + 417942208512z`. -/
def route12r146692 : Chain :=
  ⟨⟨346090532626, 417942208512⟩, 18,
    [⟨⟨128037105595, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨108031307851, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r146692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 346090532626 417942208512 :=
  path (face J) hinv route12r146692 (by decide +kernel)

/-- Row (2,12), `t = 146771 + 177147z`: buyer `346276917010 + 417942208512z`. -/
def route12r146771 : Chain :=
  ⟨⟨346276917010, 417942208512⟩, 18,
    [⟨⟨68400378667, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨20266778827, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨36029829106, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9007457275, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨128106058996, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r146771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 346276917010 417942208512 :=
  path (face J) hinv route12r146771 (by decide +kernel)

/-- Row (2,12), `t = 146903 + 177147z`: buyer `346588344082 + 417942208512z`. -/
def route12r146903 : Chain :=
  ⟨⟨346588344082, 417942208512⟩, 18,
    [⟨⟨13523337307, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨256442544523, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r146903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 346588344082 417942208512 :=
  path (face J) hinv route12r146903 (by decide +kernel)

/-- Row (2,12), `t = 147176 + 177147z`: buyer `347232431890 + 417942208512z`. -/
def route12r147176 : Chain :=
  ⟨⟨347232431890, 417942208512⟩, 18,
    [⟨⟨68589122347, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨243872435188, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨256919108491, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r147176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347232431890 417942208512 :=
  path (face J) hinv route12r147176 (by decide +kernel)

/-- Row (2,12), `t = 147205 + 177147z`: buyer `347300851474 + 417942208512z`. -/
def route12r147205 : Chain :=
  ⟨⟨347300851474, 417942208512⟩, 18,
    [⟨⟨293035093426, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨243920488267, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨54204552955, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨128484866251, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r147205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347300851474 417942208512 :=
  path (face J) hinv route12r147205 (by decide +kernel)

/-- Row (2,12), `t = 147376 + 177147z`: buyer `347704291090 + 417942208512z`. -/
def route12r147376 : Chain :=
  ⟨⟨347704291090, 417942208512⟩, 18,
    [⟨⟨91576438804, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨128634119803, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r147376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 347704291090 417942208512 :=
  path (face J) hinv route12r147376 (by decide +kernel)

/-- Row (2,12), `t = 147751 + 177147z`: buyer `348589027090 + 417942208512z`. -/
def route12r147751 : Chain :=
  ⟨⟨348589027090, 417942208512⟩, 18,
    [⟨⟨96721072660, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨64480715083, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨128961430219, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r147751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 348589027090 417942208512 :=
  path (face J) hinv route12r147751 (by decide +kernel)

/-- Row (2,12), `t = 147832 + 177147z`: buyer `348780130066 + 417942208512z`. -/
def route12r147832 : Chain :=
  ⟨⟨348780130066, 417942208512⟩, 18,
    [⟨⟨294283234738, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨163306288603, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨64516064626, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨64516064635, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r147832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 348780130066 417942208512 :=
  path (face J) hinv route12r147832 (by decide +kernel)

/-- Row (2,12), `t = 147967 + 177147z`: buyer `349098635026 + 417942208512z`. -/
def route12r147967 : Chain :=
  ⟨⟨349098635026, 417942208512⟩, 18,
    [⟨⟨64574980507, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨81727709707, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨326910838834, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r147967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349098635026 417942208512 :=
  path (face J) hinv route12r147967 (by decide +kernel)

/-- Row (2,12), `t = 148105 + 177147z`: buyer `349424217874 + 417942208512z`. -/
def route12r148105 : Chain :=
  ⟨⟨349424217874, 417942208512⟩, 18,
    [⟨⟨92029423636, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨193905616852, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨92029423627, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨64635205627, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r148105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349424217874 417942208512 :=
  path (face J) hinv route12r148105 (by decide +kernel)

/-- Row (2,12), `t = 148172 + 177147z`: buyer `349582290706 + 417942208512z`. -/
def route12r148172 : Chain :=
  ⟨⟨349582290706, 417942208512⟩, 18,
    [⟨⟨145495002043, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨245522816146, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨129328890715, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r148172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349582290706 417942208512 :=
  path (face J) hinv route12r148172 (by decide +kernel)

/-- Row (2,12), `t = 148324 + 177147z`: buyer `349940903698 + 417942208512z`. -/
def route12r148324 : Chain :=
  ⟨⟨349940903698, 417942208512⟩, 18,
    [⟨⟨92165505499, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨64730780146, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨258923121076, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r148324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 349940903698 417942208512 :=
  path (face J) hinv route12r148324 (by decide +kernel)

/-- Row (2,12), `t = 148597 + 177147z`: buyer `350584991506 + 417942208512z`. -/
def route12r148597 : Chain :=
  ⟨⟨350584991506, 417942208512⟩, 18,
    [⟨⟨207754069042, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨342368155, 408146688⟩, false, 8, 8⟩,
     ⟨⟨48637440820, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨259399685044, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r148597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350584991506 417942208512 :=
  path (face J) hinv route12r148597 (by decide +kernel)

/-- Row (2,12), `t = 148615 + 177147z`: buyer `350627458834 + 417942208512z`. -/
def route12r148615 : Chain :=
  ⟨⟨350627458834, 417942208512⟩, 18,
    [⟨⟨123128435467, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨259431106843, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r148615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350627458834 417942208512 :=
  path (face J) hinv route12r148615 (by decide +kernel)

/-- Row (2,12), `t = 148744 + 177147z`: buyer `350931808018 + 417942208512z`. -/
def route12r148744 : Chain :=
  ⟨⟨350931808018, 417942208512⟩, 18,
    [⟨⟨123235312555, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨13692812491, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨23106621106, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨32457037051, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r148744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 350931808018 417942208512 :=
  path (face J) hinv route12r148744 (by decide +kernel)

/-- Row (2,12), `t = 148888 + 177147z`: buyer `351271546642 + 417942208512z`. -/
def route12r148888 : Chain :=
  ⟨⟨351271546642, 417942208512⟩, 18,
    [⟨⟨259907670811, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r148888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351271546642 417942208512 :=
  path (face J) hinv route12r148888 (by decide +kernel)

/-- Row (2,12), `t = 148901 + 177147z`: buyer `351302217490 + 417942208512z`. -/
def route12r148901 : Chain :=
  ⟨⟨351302217490, 417942208512⟩, 18,
    [⟨⟨296411246002, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨74102811499, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨328974367348, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨54829061227, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨64982591083, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r148901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351302217490 417942208512 :=
  path (face J) hinv route12r148901 (by decide +kernel)

/-- Row (2,12), `t = 149143 + 177147z`: buyer `351873167122 + 417942208512z`. -/
def route12r149143 : Chain :=
  ⟨⟨351873167122, 417942208512⟩, 18,
    [⟨⟨146448457300, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨32544101620, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨146448457291, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨260352812980, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r149143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 351873167122 417942208512 :=
  path (face J) hinv route12r149143 (by decide +kernel)

/-- Row (2,12), `t = 149290 + 177147z`: buyer `352219983634 + 417942208512z`. -/
def route12r149290 : Chain :=
  ⟨⟨352219983634, 417942208512⟩, 18,
    [⟨⟨82458450667, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨1087098715, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨8144044507, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨130304712178, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨32576178043, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r149290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 352219983634 417942208512 :=
  path (face J) hinv route12r149290 (by decide +kernel)

/-- Row (2,12), `t = 149475 + 177147z`: buyer `352656453394 + 417942208512z`. -/
def route12r149475 : Chain :=
  ⟨⟨352656453394, 417942208512⟩, 18,
    [⟨⟨313472403019, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨65233092619, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨330242531572, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r149475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 352656453394 417942208512 :=
  path (face J) hinv route12r149475 (by decide +kernel)

/-- Row (2,12), `t = 149565 + 177147z`: buyer `352868790034 + 417942208512z`. -/
def route12r149565 : Chain :=
  ⟨⟨352868790034, 417942208512⟩, 18,
    [⟨⟨313661146699, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨48954277396, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨82610343154, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨27912472651, 33059881728⟩, false, 8, 8⟩,
     ⟨⟨65272369906, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r149565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 352868790034 417942208512 :=
  path (face J) hinv route12r149565 (by decide +kernel)

/-- Row (2,12), `t = 149651 + 177147z`: buyer `353071689490 + 417942208512z`. -/
def route12r149651 : Chain :=
  ⟨⟨353071689490, 417942208512⟩, 18,
    [⟨⟨65309901499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨78460375474, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨41328921970, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨330631376347, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r149651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353071689490 417942208512 :=
  path (face J) hinv route12r149651 (by decide +kernel)

/-- Row (2,12), `t = 149666 + 177147z`: buyer `353107078930 + 417942208512z`. -/
def route12r149666 : Chain :=
  ⟨⟨353107078930, 417942208512⟩, 18,
    [⟨⟨73481003668, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨261265790836, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r149666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353107078930 417942208512 :=
  path (face J) hinv route12r149666 (by decide +kernel)

/-- Row (2,12), `t = 149695 + 177147z`: buyer `353175498514 + 417942208512z`. -/
def route12r149695 : Chain :=
  ⟨⟨353175498514, 417942208512⟩, 18,
    [⟨⟨130658207419, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1090047835, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨62011610164, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r149695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353175498514 417942208512 :=
  path (face J) hinv route12r149695 (by decide +kernel)

/-- Row (2,12), `t = 149873 + 177147z`: buyer `353595453202 + 417942208512z`. -/
def route12r149873 : Chain :=
  ⟨⟨353595453202, 417942208512⟩, 18,
    [⟨⟨18395658388, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨32703392692, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r149873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353595453202 417942208512 :=
  path (face J) hinv route12r149873 (by decide +kernel)

/-- Row (2,12), `t = 149927 + 177147z`: buyer `353722855186 + 417942208512z`. -/
def route12r149927 : Chain :=
  ⟨⟨353722855186, 417942208512⟩, 18,
    [⟨⟨65430351730, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨294436582804, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r149927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353722855186 417942208512 :=
  path (face J) hinv route12r149927 (by decide +kernel)

/-- Row (2,12), `t = 150001 + 177147z`: buyer `353897443090 + 417942208512z`. -/
def route12r150001 : Chain :=
  ⟨⟨353897443090, 417942208512⟩, 18,
    [⟨⟨130925292715, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨130925292724, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r150001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 353897443090 417942208512 :=
  path (face J) hinv route12r150001 (by decide +kernel)

/-- Row (2,12), `t = 150060 + 177147z`: buyer `354036641554 + 417942208512z`. -/
def route12r150060 : Chain :=
  ⟨⟨354036641554, 417942208512⟩, 18,
    [⟨⟨314699236939, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨331534998388, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨13813958260, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨130976789563, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r150060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354036641554 417942208512 :=
  path (face J) hinv route12r150060 (by decide +kernel)

/-- Row (2,12), `t = 150151 + 177147z`: buyer `354251337490 + 417942208512z`. -/
def route12r150151 : Chain :=
  ⟨⟨354251337490, 417942208512⟩, 18,
    [⟨⟨65528108443, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨147438244018, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨221157366004, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r150151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354251337490 417942208512 :=
  path (face J) hinv route12r150151 (by decide +kernel)

/-- Row (2,12), `t = 150238 + 177147z`: buyer `354456596242 + 417942208512z`. -/
def route12r150238 : Chain :=
  ⟨⟨354456596242, 417942208512⟩, 18,
    [⟨⟨186709647403, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨131132152468, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨131132148436, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6146819668, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨147523672018, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r150238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354456596242 417942208512 :=
  path (face J) hinv route12r150238 (by decide +kernel)

/-- Row (2,12), `t = 150274 + 177147z`: buyer `354541530898 + 417942208512z`. -/
def route12r150274 : Chain :=
  ⟨⟨354541530898, 417942208512⟩, 18,
    [⟨⟨332007798475, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨24593170258, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨131163574708, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r150274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354541530898 417942208512 :=
  path (face J) hinv route12r150274 (by decide +kernel)

/-- Row (2,12), `t = 150310 + 177147z`: buyer `354626465554 + 417942208512z`. -/
def route12r150310 : Chain :=
  ⟨⟨354626465554, 417942208512⟩, 18,
    [⟨⟨131194996507, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r150310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354626465554 417942208512 :=
  path (face J) hinv route12r150310 (by decide +kernel)

/-- Row (2,12), `t = 150337 + 177147z`: buyer `354690166546 + 417942208512z`. -/
def route12r150337 : Chain :=
  ⟨⟨354690166546, 417942208512⟩, 18,
    [⟨⟨299269828018, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨262437125707, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨262437125716, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r150337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354690166546 417942208512 :=
  path (face J) hinv route12r150337 (by decide +kernel)

/-- Row (2,12), `t = 150382 + 177147z`: buyer `354796334866 + 417942208512z`. -/
def route12r150382 : Chain :=
  ⟨⟨354796334866, 417942208512⟩, 18,
    [⟨⟨32814460027, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3460900123, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨295330140244, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r150382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354796334866 417942208512 :=
  path (face J) hinv route12r150382 (by decide +kernel)

/-- Row (2,12), `t = 150388 + 177147z`: buyer `354810490642 + 417942208512z`. -/
def route12r150388 : Chain :=
  ⟨⟨354810490642, 417942208512⟩, 18,
    [⟨⟨32815769266, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨131263076692, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨49223653012, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨262526153275, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨62298686971, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r150388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354810490642 417942208512 :=
  path (face J) hinv route12r150388 (by decide +kernel)

/-- Row (2,12), `t = 150424 + 177147z`: buyer `354895425298 + 417942208512z`. -/
def route12r150424 : Chain :=
  ⟨⟨354895425298, 417942208512⟩, 18,
    [⟨⟨65647249435, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨65647249300, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨32823624754, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨62313600052, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r150424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354895425298 417942208512 :=
  path (face J) hinv route12r150424 (by decide +kernel)

/-- Row (2,12), `t = 150429 + 177147z`: buyer `354907221778 + 417942208512z`. -/
def route12r150429 : Chain :=
  ⟨⟨354907221778, 417942208512⟩, 18,
    [⟨⟨315473086027, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨332350246027, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨77019796, 90699264⟩, true, 9, 9⟩,
     ⟨⟨262597726027, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r150429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354907221778 417942208512 :=
  path (face J) hinv route12r150429 (by decide +kernel)

/-- Row (2,12), `t = 150517 + 177147z`: buyer `355114839826 + 417942208512z`. -/
def route12r150517 : Chain :=
  ⟨⟨355114839826, 417942208512⟩, 18,
    [⟨⟨221696446258, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨62352125515, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨131375671858, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r150517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355114839826 417942208512 :=
  path (face J) hinv route12r150517 (by decide +kernel)

/-- Row (2,12), `t = 150547 + 177147z`: buyer `355185618706 + 417942208512z`. -/
def route12r150547 : Chain :=
  ⟨⟨355185618706, 417942208512⟩, 18,
    [⟨⟨249458212315, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨9239193010, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨249458213332, 293534171136⟩, false, 27, 27⟩,
     ⟨⟨131401856692, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r150547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355185618706 417942208512 :=
  path (face J) hinv route12r150547 (by decide +kernel)

/-- Row (2,12), `t = 150605 + 177147z`: buyer `355322457874 + 417942208512z`. -/
def route12r150605 : Chain :=
  ⟨⟨355322457874, 417942208512⟩, 18,
    [⟨⟨65726240347, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨102813211, 120932352⟩, false, 11, 11⟩,
     ⟨⟨93582869563, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r150605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355322457874 417942208512 :=
  path (face J) hinv route12r150605 (by decide +kernel)

/-- Row (2,12), `t = 150856 + 177147z`: buyer `355914641170 + 417942208512z`. -/
def route12r150856 : Chain :=
  ⟨⟨355914641170, 417942208512⟩, 18,
    [⟨⟨131671560475, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r150856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 355914641170 417942208512 :=
  path (face J) hinv route12r150856 (by decide +kernel)

/-- Row (2,12), `t = 150958 + 177147z`: buyer `356155289362 + 417942208512z`. -/
def route12r150958 : Chain :=
  ⟨⟨356155289362, 417942208512⟩, 18,
    [⟨⟨131760588907, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r150958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356155289362 417942208512 :=
  path (face J) hinv route12r150958 (by decide +kernel)

/-- Row (2,12), `t = 151133 + 177147z`: buyer `356568166162 + 417942208512z`. -/
def route12r151133 : Chain :=
  ⟨⟨356568166162, 417942208512⟩, 18,
    [⟨⟨300854390194, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨263826667531, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨65956666843, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨27825468850, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨263826667540, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r151133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356568166162 417942208512 :=
  path (face J) hinv route12r151133 (by decide +kernel)

/-- Row (2,12), `t = 151266 + 177147z`: buyer `356881952530 + 417942208512z`. -/
def route12r151266 : Chain :=
  ⟨⟨356881952530, 417942208512⟩, 18,
    [⟨⟨317228402251, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨140990400946, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨70495200523, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨66014709931, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨264058839730, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r151266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356881952530 417942208512 :=
  path (face J) hinv route12r151266 (by decide +kernel)

/-- Row (2,12), `t = 151281 + 177147z`: buyer `356917341970 + 417942208512z`. -/
def route12r151281 : Chain :=
  ⟨⟨356917341970, 417942208512⟩, 18,
    [⟨⟨55705434868, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨264085024564, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r151281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 356917341970 417942208512 :=
  path (face J) hinv route12r151281 (by decide +kernel)

/-- Row (2,12), `t = 151462 + 177147z`: buyer `357344374546 + 417942208512z`. -/
def route12r151462 : Chain :=
  ⟨⟨357344374546, 417942208512⟩, 18,
    [⟨⟨301509316018, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨264400988212, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨49575185236, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨26469953650, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨83658125179, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r151462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 357344374546 417942208512 :=
  path (face J) hinv route12r151462 (by decide +kernel)

/-- Row (2,12), `t = 151606 + 177147z`: buyer `357684113170 + 417942208512z`. -/
def route12r151606 : Chain :=
  ⟨⟨357684113170, 417942208512⟩, 18,
    [⟨⟨132326181307, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r151606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 357684113170 417942208512 :=
  path (face J) hinv route12r151606 (by decide +kernel)

/-- Row (2,12), `t = 151822 + 177147z`: buyer `358193721106 + 417942208512z`. -/
def route12r151822 : Chain :=
  ⟨⟨358193721106, 417942208512⟩, 18,
    [⟨⟨265029424219, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r151822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 358193721106 417942208512 :=
  path (face J) hinv route12r151822 (by decide +kernel)

/-- Row (2,12), `t = 151896 + 177147z`: buyer `358368309010 + 417942208512z`. -/
def route12r151896 : Chain :=
  ⟨⟨358368309010, 417942208512⟩, 18,
    [⟨⟨318549608011, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨265158602731, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r151896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 358368309010 417942208512 :=
  path (face J) hinv route12r151896 (by decide +kernel)

/-- Row (2,12), `t = 152146 + 177147z`: buyer `358958133010 + 417942208512z`. -/
def route12r152146 : Chain :=
  ⟨⟨358958133010, 417942208512⟩, 18,
    [⟨⟨149397196843, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨265595016619, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r152146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 358958133010 417942208512 :=
  path (face J) hinv route12r152146 (by decide +kernel)

/-- Row (2,12), `t = 152206 + 177147z`: buyer `359099690770 + 417942208512z`. -/
def route12r152206 : Chain :=
  ⟨⟨359099690770, 417942208512⟩, 18,
    [⟨⟨106399908370, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨149456112715, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨66424938994, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16606234747, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r152206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359099690770 417942208512 :=
  path (face J) hinv route12r152206 (by decide +kernel)

/-- Row (2,12), `t = 152289 + 177147z`: buyer `359295512338 + 417942208512z`. -/
def route12r152289 : Chain :=
  ⟨⟨359295512338, 417942208512⟩, 18,
    [⟨⟨66461161339, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨252344721970, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r152289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359295512338 417942208512 :=
  path (face J) hinv route12r152289 (by decide +kernel)

/-- Row (2,12), `t = 152335 + 177147z`: buyer `359404039954 + 417942208512z`. -/
def route12r152335 : Chain :=
  ⟨⟨359404039954, 417942208512⟩, 18,
    [⟨⟨66481236379, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r152335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359404039954 417942208512 :=
  path (face J) hinv route12r152335 (by decide +kernel)

/-- Row (2,12), `t = 152350 + 177147z`: buyer `359439429394 + 417942208512z`. -/
def route12r152350 : Chain :=
  ⟨⟨359439429394, 417942208512⟩, 18,
    [⟨⟨213001143346, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨224396266411, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨265951130356, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r152350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359439429394 417942208512 :=
  path (face J) hinv route12r152350 (by decide +kernel)

/-- Row (2,12), `t = 152425 + 177147z`: buyer `359616376594 + 417942208512z`. -/
def route12r152425 : Chain :=
  ⟨⟨359616376594, 417942208512⟩, 18,
    [⟨⟨189427556395, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨133041027259, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r152425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359616376594 417942208512 :=
  path (face J) hinv route12r152425 (by decide +kernel)

/-- Row (2,12), `t = 152522 + 177147z`: buyer `359845228306 + 417942208512z`. -/
def route12r152522 : Chain :=
  ⟨⟨359845228306, 417942208512⟩, 18,
    [⟨⟨84243601684, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨224649604468, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨21348239860, 24794911296⟩, true, 6, 6⟩,
     ⟨⟨66562845778, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r152522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359845228306 417942208512 :=
  path (face J) hinv route12r152522 (by decide +kernel)

/-- Row (2,12), `t = 152549 + 177147z`: buyer `359908929298 + 417942208512z`. -/
def route12r152549 : Chain :=
  ⟨⟨359908929298, 417942208512⟩, 18,
    [⟨⟨303673159090, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨266298515803, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨79979762098, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨112344686290, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨94790829115, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r152549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359908929298 417942208512 :=
  path (face J) hinv route12r152549 (by decide +kernel)

/-- Row (2,12), `t = 152554 + 177147z`: buyer `359920725778 + 417942208512z`. -/
def route12r152554 : Chain :=
  ⟨⟨359920725778, 417942208512⟩, 18,
    [⟨⟨266307244075, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5266329778, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨126391914676, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r152554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 359920725778 417942208512 :=
  path (face J) hinv route12r152554 (by decide +kernel)

/-- Row (2,12), `t = 152623 + 177147z`: buyer `360083517202 + 417942208512z`. -/
def route12r152623 : Chain :=
  ⟨⟨360083517202, 417942208512⟩, 18,
    [⟨⟨168598775314, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨16651730836, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨266427694324, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r152623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360083517202 417942208512 :=
  path (face J) hinv route12r152623 (by decide +kernel)

/-- Row (2,12), `t = 152744 + 177147z`: buyer `360368992018 + 417942208512z`. -/
def route12r152744 : Chain :=
  ⟨⟨360368992018, 417942208512⟩, 18,
    [⟨⟨133319459314, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨24997398571, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨71183998450, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨133319459323, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r152744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360368992018 417942208512 :=
  path (face J) hinv route12r152744 (by decide +kernel)

/-- Row (2,12), `t = 152869 + 177147z`: buyer `360663904018 + 417942208512z`. -/
def route12r152869 : Chain :=
  ⟨⟨360663904018, 417942208512⟩, 18,
    [⟨⟨133428562795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12508927732, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨56290174930, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨300214266292, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r152869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360663904018 417942208512 :=
  path (face J) hinv route12r152869 (by decide +kernel)

/-- Row (2,12), `t = 152881 + 177147z`: buyer `360692215570 + 417942208512z`. -/
def route12r152881 : Chain :=
  ⟨⟨360692215570, 417942208512⟩, 18,
    [⟨⟨63331417819, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨66719518363, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r152881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 360692215570 417942208512 :=
  path (face J) hinv route12r152881 (by decide +kernel)

/-- Row (2,12), `t = 153113 + 177147z`: buyer `361239572242 + 417942208512z`. -/
def route12r153113 : Chain :=
  ⟨⟨361239572242, 417942208512⟩, 18,
    [⟨⟨23785321627, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨200462299147, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨267283065547, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r153113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361239572242 417942208512 :=
  path (face J) hinv route12r153113 (by decide +kernel)

/-- Row (2,12), `t = 153142 + 177147z`: buyer `361307991826 + 417942208512z`. -/
def route12r153142 : Chain :=
  ⟨⟨361307991826, 417942208512⟩, 18,
    [⟨⟨190318612978, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨133666844779, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r153142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361307991826 417942208512 :=
  path (face J) hinv route12r153142 (by decide +kernel)

/-- Row (2,12), `t = 153154 + 177147z`: buyer `361336303378 + 417942208512z`. -/
def route12r153154 : Chain :=
  ⟨⟨361336303378, 417942208512⟩, 18,
    [⟨⟨190333526059, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨66838659355, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r153154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361336303378 417942208512 :=
  path (face J) hinv route12r153154 (by decide +kernel)

/-- Row (2,12), `t = 153415 + 177147z`: buyer `361952079634 + 417942208512z`. -/
def route12r153415 : Chain :=
  ⟨⟨361952079634, 417942208512⟩, 18,
    [⟨⟨301286535211, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨150643267723, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨267810253714, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨133905126763, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r153415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 361952079634 417942208512 :=
  path (face J) hinv route12r153415 (by decide +kernel)

/-- Row (2,12), `t = 153478 + 177147z`: buyer `362100715282 + 417942208512z`. -/
def route12r153478 : Chain :=
  ⟨⟨362100715282, 417942208512⟩, 18,
    [⟨⟨305522478514, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨200940172363, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨267920229835, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨150705129394, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨226057693915, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r153478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362100715282 417942208512 :=
  path (face J) hinv route12r153478 (by decide +kernel)

/-- Row (2,12), `t = 153521 + 177147z`: buyer `362202165010 + 417942208512z`. -/
def route12r153521 : Chain :=
  ⟨⟨362202165010, 417942208512⟩, 18,
    [⟨⟨267995293003, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨95394808891, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r153521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362202165010 417942208512 :=
  path (face J) hinv route12r153521 (by decide +kernel)

/-- Row (2,12), `t = 153614 + 177147z`: buyer `362421579538 + 417942208512z`. -/
def route12r153614 : Chain :=
  ⟨⟨362421579538, 417942208512⟩, 18,
    [⟨⟨63635064715, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨67039409746, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r153614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362421579538 417942208512 :=
  path (face J) hinv route12r153614 (by decide +kernel)

/-- Row (2,12), `t = 153628 + 177147z`: buyer `362454609682 + 417942208512z`. -/
def route12r153628 : Chain :=
  ⟨⟨362454609682, 417942208512⟩, 18,
    [⟨⟨10606810708, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨34958971, 40310784⟩, false, 11, 11⟩,
     ⟨⟨67045519540, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r153628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362454609682 417942208512 :=
  path (face J) hinv route12r153628 (by decide +kernel)

/-- Row (2,12), `t = 153662 + 177147z`: buyer `362534825746 + 417942208512z`. -/
def route12r153662 : Chain :=
  ⟨⟨362534825746, 417942208512⟩, 18,
    [⟨⟨134120715220, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨150885804628, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r153662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362534825746 417942208512 :=
  path (face J) hinv route12r153662 (by decide +kernel)

/-- Row (2,12), `t = 153688 + 177147z`: buyer `362596167442 + 417942208512z`. -/
def route12r153688 : Chain :=
  ⟨⟨362596167442, 417942208512⟩, 18,
    [⟨⟨127331438770, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨84887625844, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨134143408747, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r153688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362596167442 417942208512 :=
  path (face J) hinv route12r153688 (by decide +kernel)

/-- Row (2,12), `t = 153747 + 177147z`: buyer `362735365906 + 417942208512z`. -/
def route12r153747 : Chain :=
  ⟨⟨362735365906, 417942208512⟩, 18,
    [⟨⟨33548726395, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5307513355, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨63690160267, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨254760641074, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r153747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362735365906 417942208512 :=
  path (face J) hinv route12r153747 (by decide +kernel)

/-- Row (2,12), `t = 153784 + 177147z`: buyer `362822659858 + 417942208512z`. -/
def route12r153784 : Chain :=
  ⟨⟨362822659858, 417942208512⟩, 18,
    [⟨⟨268454400427, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r153784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 362822659858 417942208512 :=
  path (face J) hinv route12r153784 (by decide +kernel)

/-- Row (2,12), `t = 153901 + 177147z`: buyer `363098697490 + 417942208512z`. -/
def route12r153901 : Chain :=
  ⟨⟨363098697490, 417942208512⟩, 18,
    [⟨⟨255015820459, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨1770943195, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨67164660532, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r153901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363098697490 417942208512 :=
  path (face J) hinv route12r153901 (by decide +kernel)

/-- Row (2,12), `t = 154057 + 177147z`: buyer `363466747666 + 417942208512z`. -/
def route12r154057 : Chain :=
  ⟨⟨363466747666, 417942208512⟩, 18,
    [⟨⟨151273667467, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨268930964395, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r154057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363466747666 417942208512 :=
  path (face J) hinv route12r154057 (by decide +kernel)

/-- Row (2,12), `t = 154174 + 177147z`: buyer `363742785298 + 417942208512z`. -/
def route12r154174 : Chain :=
  ⟨⟨363742785298, 417942208512⟩, 18,
    [⟨⟨37847138356, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨33641900875, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨67283801524, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r154174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363742785298 417942208512 :=
  path (face J) hinv route12r154174 (by decide +kernel)

/-- Row (2,12), `t = 154211 + 177147z`: buyer `363830079250 + 417942208512z`. -/
def route12r154211 : Chain :=
  ⟨⟨363830079250, 417942208512⟩, 18,
    [⟨⟨306981629362, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨18928110610, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨134599897675, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r154211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363830079250 417942208512 :=
  path (face J) hinv route12r154211 (by decide +kernel)

/-- Row (2,12), `t = 154223 + 177147z`: buyer `363858390802 + 417942208512z`. -/
def route12r154223 : Chain :=
  ⟨⟨363858390802, 417942208512⟩, 18,
    [⟨⟨71873262379, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨134610371371, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨80857420210, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨269220743218, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r154223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363858390802 417942208512 :=
  path (face J) hinv route12r154223 (by decide +kernel)

/-- Row (2,12), `t = 154238 + 177147z`: buyer `363893780242 + 417942208512z`. -/
def route12r154238 : Chain :=
  ⟨⟨363893780242, 417942208512⟩, 18,
    [⟨⟨307035377074, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨269246928043, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨67311732052, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨249584212, 286654464⟩, false, 17, 17⟩,
     ⟨⟨269246928052, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r154238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 363893780242 417942208512 :=
  path (face J) hinv route12r154238 (by decide +kernel)

/-- Row (2,12), `t = 154300 + 177147z`: buyer `364040056594 + 417942208512z`. -/
def route12r154300 : Chain :=
  ⟨⟨364040056594, 417942208512⟩, 18,
    [⟨⟨127838483515, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨151512276754, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨134677579339, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨134677579348, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r154300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364040056594 417942208512 :=
  path (face J) hinv route12r154300 (by decide +kernel)

/-- Row (2,12), `t = 154585 + 177147z`: buyer `364712455954 + 417942208512z`. -/
def route12r154585 : Chain :=
  ⟨⟨364712455954, 417942208512⟩, 18,
    [⟨⟨307726134706, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨269852670523, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨113844095794, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨3162335986, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨113844095380, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r154585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364712455954 417942208512 :=
  path (face J) hinv route12r154585 (by decide +kernel)

/-- Row (2,12), `t = 154636 + 177147z`: buyer `364832780050 + 417942208512z`. -/
def route12r154636 : Chain :=
  ⟨⟨364832780050, 417942208512⟩, 18,
    [⟨⟨256233722059, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨202456274068, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨269941698964, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r154636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 364832780050 417942208512 :=
  path (face J) hinv route12r154636 (by decide +kernel)

/-- Row (2,12), `t = 154816 + 177147z`: buyer `365257453330 + 417942208512z`. -/
def route12r154816 : Chain :=
  ⟨⟨365257453330, 417942208512⟩, 18,
    [⟨⟨72149620411, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨57007107442, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨228028429972, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨135127958482, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r154816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365257453330 417942208512 :=
  path (face J) hinv route12r154816 (by decide +kernel)

/-- Row (2,12), `t = 154909 + 177147z`: buyer `365476867858 + 417942208512z`. -/
def route12r154909 : Chain :=
  ⟨⟨365476867858, 417942208512⟩, 18,
    [⟨⟨96257282068, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨33802282900, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨270418262932, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r154909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365476867858 417942208512 :=
  path (face J) hinv route12r154909 (by decide +kernel)

/-- Row (2,12), `t = 154955 + 177147z`: buyer `365585395474 + 417942208512z`. -/
def route12r154955 : Chain :=
  ⟨⟨365585395474, 417942208512⟩, 18,
    [⟨⟨135249281524, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨171174871954, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r154955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 365585395474 417942208512 :=
  path (face J) hinv route12r154955 (by decide +kernel)

/-- Row (2,12), `t = 155341 + 177147z`: buyer `366496083730 + 417942208512z`. -/
def route12r155341 : Chain :=
  ⟨⟨366496083730, 417942208512⟩, 18,
    [⟨⟨67793096530, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r155341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366496083730 417942208512 :=
  path (face J) hinv route12r155341 (by decide +kernel)

/-- Row (2,12), `t = 155369 + 177147z`: buyer `366562144018 + 417942208512z`. -/
def route12r155369 : Chain :=
  ⟨⟨366562144018, 417942208512⟩, 18,
    [⟨⟨135610632235, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨954588916, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨57210735403, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨228842941915, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨257448309652, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r155369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366562144018 417942208512 :=
  path (face J) hinv route12r155369 (by decide +kernel)

/-- Row (2,12), `t = 155465 + 177147z`: buyer `366788636434 + 417942208512z`. -/
def route12r155465 : Chain :=
  ⟨⟨366788636434, 417942208512⟩, 18,
    [⟨⟨271388847412, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨12721352212, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨96602768443, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r155465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366788636434 417942208512 :=
  path (face J) hinv route12r155465 (by decide +kernel)

/-- Row (2,12), `t = 155471 + 177147z`: buyer `366802792210 + 417942208512z`. -/
def route12r155471 : Chain :=
  ⟨⟨366802792210, 417942208512⟩, 18,
    [⟨⟨135699660667, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨81511731595, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨42936220756, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨203549490964, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨228993177394, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r155471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 366802792210 417942208512 :=
  path (face J) hinv route12r155471 (by decide +kernel)

/-- Row (2,12), `t = 155575 + 177147z`: buyer `367048158994 + 417942208512z`. -/
def route12r155575 : Chain :=
  ⟨⟨367048158994, 417942208512⟩, 18,
    [⟨⟨33947608690, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25460706475, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨271580869531, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r155575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367048158994 417942208512 :=
  path (face J) hinv route12r155575 (by decide +kernel)

/-- Row (2,12), `t = 155678 + 177147z`: buyer `367291166482 + 417942208512z`. -/
def route12r155678 : Chain :=
  ⟨⟨367291166482, 417942208512⟩, 18,
    [⟨⟨343947100555, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨50955126004, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1700422066, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨135880336027, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r155678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367291166482 417942208512 :=
  path (face J) hinv route12r155678 (by decide +kernel)

/-- Row (2,12), `t = 155701 + 177147z`: buyer `367345430290 + 417942208512z`. -/
def route12r155701 : Chain :=
  ⟨⟨367345430290, 417942208512⟩, 18,
    [⟨⟨171998957755, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨135900411067, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r155701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367345430290 417942208512 :=
  path (face J) hinv route12r155701 (by decide +kernel)

/-- Row (2,12), `t = 155797 + 177147z`: buyer `367571922706 + 417942208512z`. -/
def route12r155797 : Chain :=
  ⟨⟨367571922706, 417942208512⟩, 18,
    [⟨⟨258157509490, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨12101133259, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨271968405067, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r155797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367571922706 417942208512 :=
  path (face J) hinv route12r155797 (by decide +kernel)

/-- Row (2,12), `t = 155871 + 177147z`: buyer `367746510610 + 417942208512z`. -/
def route12r155871 : Chain :=
  ⟨⟨367746510610, 417942208512⟩, 18,
    [⟨⟨306109781515, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨272097583579, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨129140064082, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r155871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367746510610 417942208512 :=
  path (face J) hinv route12r155871 (by decide +kernel)

/-- Row (2,12), `t = 155915 + 177147z`: buyer `367850319634 + 417942208512z`. -/
def route12r155915 : Chain :=
  ⟨⟨367850319634, 417942208512⟩, 18,
    [⟨⟨57411785899, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1277258059, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨136087196212, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r155915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367850319634 417942208512 :=
  path (face J) hinv route12r155915 (by decide +kernel)

/-- Row (2,12), `t = 155978 + 177147z`: buyer `367998955282 + 417942208512z`. -/
def route12r155978 : Chain :=
  ⟨⟨367998955282, 417942208512⟩, 18,
    [⟨⟨310499118514, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨272284368715, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨272284369012, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨327110182804, 371504185344⟩, false, 21, 21⟩,
     ⟨⟨272284368724, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r155978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 367998955282 417942208512 :=
  path (face J) hinv route12r155978 (by decide +kernel)

/-- Row (2,12), `t = 156223 + 177147z`: buyer `368576982802 + 417942208512z`. -/
def route12r156223 : Chain :=
  ⟨⟨368576982802, 417942208512⟩, 18,
    [⟨⟨272712054331, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r156223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368576982802 417942208512 :=
  path (face J) hinv route12r156223 (by decide +kernel)

/-- Row (2,12), `t = 156251 + 177147z`: buyer `368643043090 + 417942208512z`. -/
def route12r156251 : Chain :=
  ⟨⟨368643043090, 417942208512⟩, 18,
    [⟨⟨194182343668, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨136380466315, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨272760932692, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r156251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368643043090 417942208512 :=
  path (face J) hinv route12r156251 (by decide +kernel)

/-- Row (2,12), `t = 156256 + 177147z`: buyer `368654839570 + 417942208512z`. -/
def route12r156256 : Chain :=
  ⟨⟨368654839570, 417942208512⟩, 18,
    [⟨⟨109231063570, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨272769660946, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨1137823579, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨64729519156, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r156256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368654839570 417942208512 :=
  path (face J) hinv route12r156256 (by decide +kernel)

/-- Row (2,12), `t = 156343 + 177147z`: buyer `368860098322 + 417942208512z`. -/
def route12r156343 : Chain :=
  ⟨⟨368860098322, 417942208512⟩, 18,
    [⟨⟨204691149739, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨115138771723, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨4047847444, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨272921533003, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r156343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 368860098322 417942208512 :=
  path (face J) hinv route12r156343 (by decide +kernel)

/-- Row (2,12), `t = 156542 + 177147z`: buyer `369329598226 + 417942208512z`. -/
def route12r156542 : Chain :=
  ⟨⟨369329598226, 417942208512⟩, 18,
    [⟨⟨36476997355, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨273268918459, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r156542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369329598226 417942208512 :=
  path (face J) hinv route12r156542 (by decide +kernel)

/-- Row (2,12), `t = 156663 + 177147z`: buyer `369615073042 + 417942208512z`. -/
def route12r156663 : Chain :=
  ⟨⟨369615073042, 417942208512⟩, 18,
    [⟨⟨17092508923, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨41068341451, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨30801256084, 34828517376⟩, true, 16, 16⟩,
     ⟨⟨64898119819, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨259592479282, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r156663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369615073042 417942208512 :=
  path (face J) hinv route12r156663 (by decide +kernel)

/-- Row (2,12), `t = 156718 + 177147z`: buyer `369744834322 + 417942208512z`. -/
def route12r156718 : Chain :=
  ⟨⟨369744834322, 417942208512⟩, 18,
    [⟨⟨311972203954, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨86561204923, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨25647764338, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨273576153835, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r156718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369744834322 417942208512 :=
  path (face J) hinv route12r156718 (by decide +kernel)

/-- Row (2,12), `t = 156815 + 177147z`: buyer `369973686034 + 417942208512z`. -/
def route12r156815 : Chain :=
  ⟨⟨369973686034, 417942208512⟩, 18,
    [⟨⟨73081221931, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨273745482427, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r156815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 369973686034 417942208512 :=
  path (face J) hinv route12r156815 (by decide +kernel)

/-- Row (2,12), `t = 156866 + 177147z`: buyer `370094010130 + 417942208512z`. -/
def route12r156866 : Chain :=
  ⟨⟨370094010130, 417942208512⟩, 18,
    [⟨⟨36552494827, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨146209979314, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨273834510859, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r156866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370094010130 417942208512 :=
  path (face J) hinv route12r156866 (by decide +kernel)

/-- Row (2,12), `t = 156922 + 177147z`: buyer `370226130706 + 417942208512z`. -/
def route12r156922 : Chain :=
  ⟨⟨370226130706, 417942208512⟩, 18,
    [⟨⟨73131087547, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨38521725067, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨3047128651, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨273932267572, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r156922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370226130706 417942208512 :=
  path (face J) hinv route12r156922 (by decide +kernel)

/-- Row (2,12), `t = 157139 + 177147z`: buyer `370738097938 + 417942208512z`. -/
def route12r157139 : Chain :=
  ⟨⟨370738097938, 417942208512⟩, 18,
    [⟨⟨73232216875, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1205468587, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨274311074827, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r157139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370738097938 417942208512 :=
  path (face J) hinv route12r157139 (by decide +kernel)

/-- Row (2,12), `t = 157142 + 177147z`: buyer `370745175826 + 417942208512z`. -/
def route12r157142 : Chain :=
  ⟨⟨370745175826, 417942208512⟩, 18,
    [⟨⟨137158155892, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨51434308468, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨173590791058, 195689447424⟩, false, 28, 28⟩], 18⟩

theorem row12r157142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370745175826 417942208512 :=
  path (face J) hinv route12r157142 (by decide +kernel)

/-- Row (2,12), `t = 157195 + 177147z`: buyer `370870218514 + 417942208512z`. -/
def route12r157195 : Chain :=
  ⟨⟨370870218514, 417942208512⟩, 18,
    [⟨⟨312921746866, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨274408831531, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨274408831540, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r157195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370870218514 417942208512 :=
  path (face J) hinv route12r157195 (by decide +kernel)

/-- Row (2,12), `t = 157213 + 177147z`: buyer `370912685842 + 417942208512z`. -/
def route12r157213 : Chain :=
  ⟨⟨370912685842, 417942208512⟩, 18,
    [⟨⟨97688937835, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨102915094834, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨274440253339, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r157213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 370912685842 417942208512 :=
  path (face J) hinv route12r157213 (by decide +kernel)

/-- Row (2,12), `t = 157486 + 177147z`: buyer `371556773650 + 417942208512z`. -/
def route12r157486 : Chain :=
  ⟨⟨371556773650, 417942208512⟩, 18,
    [⟨⟨274916817307, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r157486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 371556773650 417942208512 :=
  path (face J) hinv route12r157486 (by decide +kernel)

/-- Row (2,12), `t = 157537 + 177147z`: buyer `371677097746 + 417942208512z`. -/
def route12r157537 : Chain :=
  ⟨⟨371677097746, 417942208512⟩, 18,
    [⟨⟨275005845739, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r157537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 371677097746 417942208512 :=
  path (face J) hinv route12r157537 (by decide +kernel)

/-- Row (2,12), `t = 157954 + 177147z`: buyer `372660924178 + 417942208512z`. -/
def route12r157954 : Chain :=
  ⟨⟨372660924178, 417942208512⟩, 18,
    [⟨⟨137866892050, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4089557467, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨155100253483, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨116325190171, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r157954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 372660924178 417942208512 :=
  path (face J) hinv route12r157954 (by decide +kernel)

/-- Row (2,12), `t = 158083 + 177147z`: buyer `372965273362 + 417942208512z`. -/
def route12r158083 : Chain :=
  ⟨⟨372965273362, 417942208512⟩, 18,
    [⟨⟨116420192011, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨275958973675, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r158083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 372965273362 417942208512 :=
  path (face J) hinv route12r158083 (by decide +kernel)

/-- Row (2,12), `t = 158326 + 177147z`: buyer `373538582290 + 417942208512z`. -/
def route12r158326 : Chain :=
  ⟨⟨373538582290, 417942208512⟩, 18,
    [⟨⟨174898723474, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨21862340434, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨207287375986, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨69095791819, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨138191583988, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r158326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373538582290 417942208512 :=
  path (face J) hinv route12r158326 (by decide +kernel)

/-- Row (2,12), `t = 158389 + 177147z`: buyer `373687217938 + 417942208512z`. -/
def route12r158389 : Chain :=
  ⟨⟨373687217938, 417942208512⟩, 18,
    [⟨⟨98419678795, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨32806559611, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨3240154027, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1822586644, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨276493144276, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r158389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373687217938 417942208512 :=
  path (face J) hinv route12r158389 (by decide +kernel)

/-- Row (2,12), `t = 158407 + 177147z`: buyer `373729685266 + 417942208512z`. -/
def route12r158407 : Chain :=
  ⟨⟨373729685266, 417942208512⟩, 18,
    [⟨⟨315334421938, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨276524566066, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨65620575739, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r158407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373729685266 417942208512 :=
  path (face J) hinv route12r158407 (by decide +kernel)

/-- Row (2,12), `t = 158500 + 177147z`: buyer `373949099794 + 417942208512z`. -/
def route12r158500 : Chain :=
  ⟨⟨373949099794, 417942208512⟩, 18,
    [⟨⟨315519552946, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨138343456018, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r158500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373949099794 417942208512 :=
  path (face J) hinv route12r158500 (by decide +kernel)

/-- Row (2,12), `t = 158624 + 177147z`: buyer `374241652498 + 417942208512z`. -/
def route12r158624 : Chain :=
  ⟨⟨374241652498, 417942208512⟩, 18,
    [⟨⟨276903373330, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨98565702715, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r158624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374241652498 417942208512 :=
  path (face J) hinv route12r158624 (by decide +kernel)

/-- Row (2,12), `t = 158662 + 177147z`: buyer `374331305746 + 417942208512z`. -/
def route12r158662 : Chain :=
  ⟨⟨374331305746, 417942208512⟩, 18,
    [⟨⟨311590921771, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨276969708244, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r158662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374331305746 417942208512 :=
  path (face J) hinv route12r158662 (by decide +kernel)

/-- Row (2,12), `t = 158731 + 177147z`: buyer `374494097170 + 417942208512z`. -/
def route12r158731 : Chain :=
  ⟨⟨374494097170, 417942208512⟩, 18,
    [⟨⟨197264380402, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨14612176315, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨277090158484, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨277090158475, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r158731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374494097170 417942208512 :=
  path (face J) hinv route12r158731 (by decide +kernel)

/-- Row (2,12), `t = 158783 + 177147z`: buyer `374616780562 + 417942208512z`. -/
def route12r158783 : Chain :=
  ⟨⟨374616780562, 417942208512⟩, 18,
    [⟨⟨316082908594, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨32888167291, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨138590466283, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r158783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374616780562 417942208512 :=
  path (face J) hinv route12r158783 (by decide +kernel)

/-- Row (2,12), `t = 158828 + 177147z`: buyer `374722948882 + 417942208512z`. -/
def route12r158828 : Chain :=
  ⟨⟨374722948882, 417942208512⟩, 18,
    [⟨⟨277259487067, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r158828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374722948882 417942208512 :=
  path (face J) hinv route12r158828 (by decide +kernel)

/-- Row (2,12), `t = 158842 + 177147z`: buyer `374755979026 + 417942208512z`. -/
def route12r158842 : Chain :=
  ⟨⟨374755979026, 417942208512⟩, 18,
    [⟨⟨34660490779, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨77986104139, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨138641963122, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r158842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374755979026 417942208512 :=
  path (face J) hinv route12r158842 (by decide +kernel)

/-- Row (2,12), `t = 158872 + 177147z`: buyer `374826757906 + 417942208512z`. -/
def route12r158872 : Chain :=
  ⟨⟨374826757906, 417942208512⟩, 18,
    [⟨⟨58500624916, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨138668147956, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r158872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374826757906 417942208512 :=
  path (face J) hinv route12r158872 (by decide +kernel)

/-- Row (2,12), `t = 158931 + 177147z`: buyer `374965956370 + 417942208512z`. -/
def route12r158931 : Chain :=
  ⟨⟨374965956370, 417942208512⟩, 18,
    [⟨⟨24689116468, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨138719644795, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r158931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 374965956370 417942208512 :=
  path (face J) hinv route12r158931 (by decide +kernel)

/-- Row (2,12), `t = 159004 + 177147z`: buyer `375138184978 + 417942208512z`. -/
def route12r159004 : Chain :=
  ⟨⟨375138184978, 417942208512⟩, 18,
    [⟨⟨32933942164, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨277566722443, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r159004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375138184978 417942208512 :=
  path (face J) hinv route12r159004 (by decide +kernel)

/-- Row (2,12), `t = 159010 + 177147z`: buyer `375152340754 + 417942208512z`. -/
def route12r159010 : Chain :=
  ⟨⟨375152340754, 417942208512⟩, 18,
    [⟨⟨263481479371, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨138788598187, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r159010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375152340754 417942208512 :=
  path (face J) hinv route12r159010 (by decide +kernel)

/-- Row (2,12), `t = 159056 + 177147z`: buyer `375260868370 + 417942208512z`. -/
def route12r159056 : Chain :=
  ⟨⟨375260868370, 417942208512⟩, 18,
    [⟨⟨138828748267, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r159056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375260868370 417942208512 :=
  path (face J) hinv route12r159056 (by decide +kernel)

/-- Row (2,12), `t = 159071 + 177147z`: buyer `375296257810 + 417942208512z`. -/
def route12r159071 : Chain :=
  ⟨⟨375296257810, 417942208512⟩, 18,
    [⟨⟨69420920338, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26032845106, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨87860852308, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r159071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375296257810 417942208512 :=
  path (face J) hinv route12r159071 (by decide +kernel)

/-- Row (2,12), `t = 159388 + 177147z`: buyer `376044154642 + 417942208512z`. -/
def route12r159388 : Chain :=
  ⟨⟨376044154642, 417942208512⟩, 18,
    [⟨⟨117381257227, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨176071885867, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨10445670964, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨234762514516, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨264107828827, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨139118527090, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r159388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 376044154642 417942208512 :=
  path (face J) hinv route12r159388 (by decide +kernel)

/-- Row (2,12), `t = 159517 + 177147z`: buyer `376348503826 + 417942208512z`. -/
def route12r159517 : Chain :=
  ⟨⟨376348503826, 417942208512⟩, 18,
    [⟨⟨278462243764, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨156635012107, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r159517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 376348503826 417942208512 :=
  path (face J) hinv route12r159517 (by decide +kernel)

/-- Row (2,12), `t = 159542 + 177147z`: buyer `376407486226 + 417942208512z`. -/
def route12r159542 : Chain :=
  ⟨⟨376407486226, 417942208512⟩, 18,
    [⟨⟨317593816498, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨132181504075, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨139252942603, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨69626471284, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r159542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 376407486226 417942208512 :=
  path (face J) hinv route12r159542 (by decide +kernel)

/-- Row (2,12), `t = 159634 + 177147z`: buyer `376624541458 + 417942208512z`. -/
def route12r159634 : Chain :=
  ⟨⟨376624541458, 417942208512⟩, 18,
    [⟨⟨278666485435, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨58781211796, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨156749899339, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨39187474516, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r159634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 376624541458 417942208512 :=
  path (face J) hinv route12r159634 (by decide +kernel)

/-- Row (2,12), `t = 159772 + 177147z`: buyer `376950124306 + 417942208512z`. -/
def route12r159772 : Chain :=
  ⟨⟨376950124306, 417942208512⟩, 18,
    [⟨⟨12409880635, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨278907385915, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r159772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 376950124306 417942208512 :=
  path (face J) hinv route12r159772 (by decide +kernel)

/-- Row (2,12), `t = 159897 + 177147z`: buyer `377245036306 + 417942208512z`. -/
def route12r159897 : Chain :=
  ⟨⟨377245036306, 417942208512⟩, 18,
    [⟨⟨335328921163, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨279125592859, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r159897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377245036306 417942208512 :=
  path (face J) hinv route12r159897 (by decide +kernel)

/-- Row (2,12), `t = 159933 + 177147z`: buyer `377329970962 + 417942208512z`. -/
def route12r159933 : Chain :=
  ⟨⟨377329970962, 417942208512⟩, 18,
    [⟨⟨335404418635, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨104695663636, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2760530194, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨55900736443, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨69797109115, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r159933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377329970962 417942208512 :=
  path (face J) hinv route12r159933 (by decide +kernel)

/-- Row (2,12), `t = 159971 + 177147z`: buyer `377419624210 + 417942208512z`. -/
def route12r159971 : Chain :=
  ⟨⟨377419624210, 417942208512⟩, 18,
    [⟨⟨132536932507, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨279254771371, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r159971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377419624210 417942208512 :=
  path (face J) hinv route12r159971 (by decide +kernel)

/-- Row (2,12), `t = 160046 + 177147z`: buyer `377596571410 + 417942208512z`. -/
def route12r160046 : Chain :=
  ⟨⟨377596571410, 417942208512⟩, 18,
    [⟨⟨139692847762, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨209539271602, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨353597520916, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r160046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377596571410 417942208512 :=
  path (face J) hinv route12r160046 (by decide +kernel)

/-- Row (2,12), `t = 160079 + 177147z`: buyer `377674428178 + 417942208512z`. -/
def route12r160079 : Chain :=
  ⟨⟨377674428178, 417942208512⟩, 18,
    [⟨⟨58945071547, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨83927650699, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨49734904114, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨39296714356, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨139721651083, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r160079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377674428178 417942208512 :=
  path (face J) hinv route12r160079 (by decide +kernel)

/-- Row (2,12), `t = 160214 + 177147z`: buyer `377992933138 + 417942208512z`. -/
def route12r160214 : Chain :=
  ⟨⟨377992933138, 417942208512⟩, 18,
    [⟨⟨176984345458, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨139839482836, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r160214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377992933138 417942208512 :=
  path (face J) hinv route12r160214 (by decide +kernel)

/-- Row (2,12), `t = 160568 + 177147z`: buyer `378828123922 + 417942208512z`. -/
def route12r160568 : Chain :=
  ⟨⟨378828123922, 417942208512⟩, 18,
    [⟨⟨280296927730, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨99773662267, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r160568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 378828123922 417942208512 :=
  path (face J) hinv route12r160568 (by decide +kernel)

/-- Row (2,12), `t = 160573 + 177147z`: buyer `378839920402 + 417942208512z`. -/
def route12r160573 : Chain :=
  ⟨⟨378839920402, 417942208512⟩, 18,
    [⟨⟨280305656011, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1847717947, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨133035692212, 146767085568⟩, false, 26, 26⟩], 18⟩

theorem row12r160573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 378839920402 417942208512 :=
  path (face J) hinv route12r160573 (by decide +kernel)

/-- Row (2,12), `t = 160698 + 177147z`: buyer `379134832402 + 417942208512z`. -/
def route12r160698 : Chain :=
  ⟨⟨379134832402, 417942208512⟩, 18,
    [⟨⟨29586501172, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨280523862964, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r160698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 379134832402 417942208512 :=
  path (face J) hinv route12r160698 (by decide +kernel)

/-- Row (2,12), `t = 160716 + 177147z`: buyer `379177299730 + 417942208512z`. -/
def route12r160716 : Chain :=
  ⟨⟨379177299730, 417942208512⟩, 18,
    [⟨⟨280555284763, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r160716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 379177299730 417942208512 :=
  path (face J) hinv route12r160716 (by decide +kernel)

/-- Row (2,12), `t = 160966 + 177147z`: buyer `379767123730 + 417942208512z`. -/
def route12r160966 : Chain :=
  ⟨⟨379767123730, 417942208512⟩, 18,
    [⟨⟨320428510642, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨50010485428, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨280991698651, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r160966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 379767123730 417942208512 :=
  path (face J) hinv route12r160966 (by decide +kernel)

/-- Row (2,12), `t = 161089 + 177147z`: buyer `380057317138 + 417942208512z`. -/
def route12r161089 : Chain :=
  ⟨⟨380057317138, 417942208512⟩, 18,
    [⟨⟨112609575442, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨140603207131, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨88975467019, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨355901868082, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r161089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380057317138 417942208512 :=
  path (face J) hinv route12r161089 (by decide +kernel)

/-- Row (2,12), `t = 161323 + 177147z`: buyer `380609392402 + 417942208512z`. -/
def route12r161323 : Chain :=
  ⟨⟨380609392402, 417942208512⟩, 18,
    [⟨⟨321139174834, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨281614897675, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨66828535291, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r161323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380609392402 417942208512 :=
  path (face J) hinv route12r161323 (by decide +kernel)

/-- Row (2,12), `t = 161391 + 177147z`: buyer `380769824530 + 417942208512z`. -/
def route12r161391 : Chain :=
  ⟨⟨380769824530, 417942208512⟩, 18,
    [⟨⟨321274539442, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨316950302539, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨56410344370, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨56410344379, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨35216700283, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r161391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380769824530 417942208512 :=
  path (face J) hinv route12r161391 (by decide +kernel)

/-- Row (2,12), `t = 161431 + 177147z`: buyer `380864196370 + 417942208512z`. -/
def route12r161431 : Chain :=
  ⟨⟨380864196370, 417942208512⟩, 18,
    [⟨⟨37616216923, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨140901714235, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨356657464180, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r161431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 380864196370 417942208512 :=
  path (face J) hinv route12r161431 (by decide +kernel)

/-- Row (2,12), `t = 161494 + 177147z`: buyer `381012832018 + 417942208512z`. -/
def route12r161494 : Chain :=
  ⟨⟨381012832018, 417942208512⟩, 18,
    [⟨⟨281913404779, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨105717526804, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨200698117588, 220150628352⟩, false, 25, 25⟩,
     ⟨⟨281913404788, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r161494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 381012832018 417942208512 :=
  path (face J) hinv route12r161494 (by decide +kernel)

/-- Row (2,12), `t = 161767 + 177147z`: buyer `381656919826 + 417942208512z`. -/
def route12r161767 : Chain :=
  ⟨⟨381656919826, 417942208512⟩, 18,
    [⟨⟨282389968747, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨5584371931, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨282389968756, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r161767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 381656919826 417942208512 :=
  path (face J) hinv route12r161767 (by decide +kernel)

/-- Row (2,12), `t = 161865 + 177147z`: buyer `381888130834 + 417942208512z`. -/
def route12r161865 : Chain :=
  ⟨⟨381888130834, 417942208512⟩, 18,
    [⟨⟨119205440011, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨141280521499, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r161865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 381888130834 417942208512 :=
  path (face J) hinv route12r161865 (by decide +kernel)

/-- Row (2,12), `t = 161937 + 177147z`: buyer `382058000146 + 417942208512z`. -/
def route12r161937 : Chain :=
  ⟨⟨382058000146, 417942208512⟩, 18,
    [⟨⟨35335841275, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨212015047627, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨318022571476, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r161937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382058000146 417942208512 :=
  path (face J) hinv route12r161937 (by decide +kernel)

/-- Row (2,12), `t = 162026 + 177147z`: buyer `382267977490 + 417942208512z`. -/
def route12r162026 : Chain :=
  ⟨⟨382267977490, 417942208512⟩, 18,
    [⟨⟨141421046770, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨84948439474, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨141421046482, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨100679631931, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r162026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382267977490 417942208512 :=
  path (face J) hinv route12r162026 (by decide +kernel)

/-- Row (2,12), `t = 162102 + 177147z`: buyer `382447283986 + 417942208512z`. -/
def route12r162102 : Chain :=
  ⟨⟨382447283986, 417942208512⟩, 18,
    [⟨⟨339953141323, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨26528884084, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨141487381684, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r162102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382447283986 417942208512 :=
  path (face J) hinv route12r162102 (by decide +kernel)

/-- Row (2,12), `t = 162119 + 177147z`: buyer `382487392018 + 417942208512z`. -/
def route12r162119 : Chain :=
  ⟨⟨382487392018, 417942208512⟩, 18,
    [⟨⟨283004439499, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨50368710034, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨70751109844, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨318379994452, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r162119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382487392018 417942208512 :=
  path (face J) hinv route12r162119 (by decide +kernel)

/-- Row (2,12), `t = 162165 + 177147z`: buyer `382595919634 + 417942208512z`. -/
def route12r162165 : Chain :=
  ⟨⟨382595919634, 417942208512⟩, 18,
    [⟨⟨340085261899, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨238852749259, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨283084739668, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r162165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382595919634 417942208512 :=
  path (face J) hinv route12r162165 (by decide +kernel)

/-- Row (2,12), `t = 162226 + 177147z`: buyer `382739836690 + 417942208512z`. -/
def route12r162226 : Chain :=
  ⟨⟨382739836690, 417942208512⟩, 18,
    [⟨⟨79647531931, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨47842479604, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨212393418571, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨70797806164, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r162226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382739836690 417942208512 :=
  path (face J) hinv route12r162226 (by decide +kernel)

/-- Row (2,12), `t = 162388 + 177147z`: buyer `383122042642 + 417942208512z`. -/
def route12r162388 : Chain :=
  ⟨⟨383122042642, 417942208512⟩, 18,
    [⟨⟨141737010427, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r162388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383122042642 417942208512 :=
  path (face J) hinv route12r162388 (by decide +kernel)

/-- Row (2,12), `t = 162563 + 177147z`: buyer `383534919442 + 417942208512z`. -/
def route12r162563 : Chain :=
  ⟨⟨383534919442, 417942208512⟩, 18,
    [⟨⟨89789610763, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨89789610772, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨283779510580, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r162563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383534919442 417942208512 :=
  path (face J) hinv route12r162563 (by decide +kernel)

/-- Row (2,12), `t = 162581 + 177147z`: buyer `383577386770 + 417942208512z`. -/
def route12r162581 : Chain :=
  ⟨⟨383577386770, 417942208512⟩, 18,
    [⟨⟨134699329234, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨283810932379, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r162581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383577386770 417942208512 :=
  path (face J) hinv route12r162581 (by decide +kernel)

/-- Row (2,12), `t = 162655 + 177147z`: buyer `383751974674 + 417942208512z`. -/
def route12r162655 : Chain :=
  ⟨⟨383751974674, 417942208512⟩, 18,
    [⟨⟨119787234283, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨106477541524, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨283940110891, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r162655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383751974674 417942208512 :=
  path (face J) hinv route12r162655 (by decide +kernel)

/-- Row (2,12), `t = 162836 + 177147z`: buyer `384179007250 + 417942208512z`. -/
def route12r162836 : Chain :=
  ⟨⟨384179007250, 417942208512⟩, 18,
    [⟨⟨324151037362, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨179880797170, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨239841062164, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨13012210, 14155776⟩, true, 19, 19⟩,
     ⟨⟨284256074548, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r162836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384179007250 417942208512 :=
  path (face J) hinv route12r162836 (by decide +kernel)

/-- Row (2,12), `t = 162898 + 177147z`: buyer `384325283602 + 417942208512z`. -/
def route12r162898 : Chain :=
  ⟨⟨384325283602, 417942208512⟩, 18,
    [⟨⟨142182152587, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5623415218, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨142182152596, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r162898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384325283602 417942208512 :=
  path (face J) hinv route12r162898 (by decide +kernel)

/-- Row (2,12), `t = 162946 + 177147z`: buyer `384438529810 + 417942208512z`. -/
def route12r162946 : Chain :=
  ⟨⟨384438529810, 417942208512⟩, 18,
    [⟨⟨324370009522, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨106668036244, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨35556012082, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r162946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384438529810 417942208512 :=
  path (face J) hinv route12r162946 (by decide +kernel)

/-- Row (2,12), `t = 163127 + 177147z`: buyer `384865562386 + 417942208512z`. -/
def route12r163127 : Chain :=
  ⟨⟨384865562386, 417942208512⟩, 18,
    [⟨⟨324730318258, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨160179783922, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨284764060315, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r163127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 384865562386 417942208512 :=
  path (face J) hinv route12r163127 (by decide +kernel)

/-- Row (2,12), `t = 163400 + 177147z`: buyer `385509650194 + 417942208512z`. -/
def route12r163400 : Chain :=
  ⟨⟨385509650194, 417942208512⟩, 18,
    [⟨⟨285240624283, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r163400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385509650194 417942208512 :=
  path (face J) hinv route12r163400 (by decide +kernel)

/-- Row (2,12), `t = 163414 + 177147z`: buyer `385542680338 + 417942208512z`. -/
def route12r163414 : Chain :=
  ⟨⟨385542680338, 417942208512⟩, 18,
    [⟨⟨101542105108, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨320923196596, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨142632531730, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r163414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385542680338 417942208512 :=
  path (face J) hinv route12r163414 (by decide +kernel)

/-- Row (2,12), `t = 163492 + 177147z`: buyer `385726705426 + 417942208512z`. -/
def route12r163492 : Chain :=
  ⟨⟨385726705426, 417942208512⟩, 18,
    [⟨⟨101590572619, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨33863524219, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨26756364763, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨120403641556, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨285401224594, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r163492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 385726705426 417942208512 :=
  path (face J) hinv route12r163492 (by decide +kernel)

/-- Row (2,12), `t = 163618 + 177147z`: buyer `386023976722 + 417942208512z`. -/
def route12r163618 : Chain :=
  ⟨⟨386023976722, 417942208512⟩, 18,
    [⟨⟨35702647147, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨361489302388, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r163618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 386023976722 417942208512 :=
  path (face J) hinv route12r163618 (by decide +kernel)

/-- Row (2,12), `t = 163765 + 177147z`: buyer `386370793234 + 417942208512z`. -/
def route12r163765 : Chain :=
  ⟨⟨386370793234, 417942208512⟩, 18,
    [⟨⟨326000356786, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨107204170708, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨71469447211, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨35734723570, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r163765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 386370793234 417942208512 :=
  path (face J) hinv route12r163765 (by decide +kernel)

/-- Row (2,12), `t = 163928 + 177147z`: buyer `386755358482 + 417942208512z`. -/
def route12r163928 : Chain :=
  ⟨⟨386755358482, 417942208512⟩, 18,
    [⟨⟨135815324788, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨362174199499, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨9549515026, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨286162330420, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r163928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 386755358482 417942208512 :=
  path (face J) hinv route12r163928 (by decide +kernel)

/-- Row (2,12), `t = 163960 + 177147z`: buyer `386830855954 + 417942208512z`. -/
def route12r163960 : Chain :=
  ⟨⟨386830855954, 417942208512⟩, 18,
    [⟨⟨45280612306, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨50940688843, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨143109095698, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r163960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 386830855954 417942208512 :=
  path (face J) hinv route12r163960 (by decide +kernel)

/-- Row (2,12), `t = 164038 + 177147z`: buyer `387014881042 + 417942208512z`. -/
def route12r164038 : Chain :=
  ⟨⟨387014881042, 417942208512⟩, 18,
    [⟨⟨203859690418, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨135906460372, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨80537161492, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨286354352530, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r164038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387014881042 417942208512 :=
  path (face J) hinv route12r164038 (by decide +kernel)

/-- Row (2,12), `t = 164077 + 177147z`: buyer `387106893586 + 417942208512z`. -/
def route12r164077 : Chain :=
  ⟨⟨387106893586, 417942208512⟩, 18,
    [⟨⟨203908157938, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨53704206091, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨22656461995, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨241668927892, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨22965570100, 24794911296⟩, true, 6, 6⟩,
     ⟨⟨71605608274, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r164077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387106893586 417942208512 :=
  path (face J) hinv route12r164077 (by decide +kernel)

/-- Row (2,12), `t = 164311 + 177147z`: buyer `387658968850 + 417942208512z`. -/
def route12r164311 : Chain :=
  ⟨⟨387658968850, 417942208512⟩, 18,
    [⟨⟨51049740754, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨286830916498, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r164311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387658968850 417942208512 :=
  path (face J) hinv route12r164311 (by decide +kernel)

/-- Row (2,12), `t = 164372 + 177147z`: buyer `387802885906 + 417942208512z`. -/
def route12r164372 : Chain :=
  ⟨⟨387802885906, 417942208512⟩, 18,
    [⟨⟨161402288338, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨286937401483, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r164372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387802885906 417942208512 :=
  path (face J) hinv route12r164372 (by decide +kernel)

/-- Row (2,12), `t = 164377 + 177147z`: buyer `387814682386 + 417942208512z`. -/
def route12r164377 : Chain :=
  ⟨⟨387814682386, 417942208512⟩, 18,
    [⟨⟨327218638258, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨286946129755, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨6725299915, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨80703598996, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r164377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 387814682386 417942208512 :=
  path (face J) hinv route12r164377 (by decide +kernel)

/-- Row (2,12), `t = 164469 + 177147z`: buyer `388031737618 + 417942208512z`. -/
def route12r164469 : Chain :=
  ⟨⟨388031737618, 417942208512⟩, 18,
    [⟨⟨344917100107, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨287106730075, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r164469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388031737618 417942208512 :=
  path (face J) hinv route12r164469 (by decide +kernel)

/-- Row (2,12), `t = 164543 + 177147z`: buyer `388206325522 + 417942208512z`. -/
def route12r164543 : Chain :=
  ⟨⟨388206325522, 417942208512⟩, 18,
    [⟨⟨107713465714, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨9585341371, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨287235908587, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r164543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388206325522 417942208512 :=
  path (face J) hinv route12r164543 (by decide +kernel)

/-- Row (2,12), `t = 164572 + 177147z`: buyer `388274745106 + 417942208512z`. -/
def route12r164572 : Chain :=
  ⟨⟨388274745106, 417942208512⟩, 18,
    [⟨⟨115044368914, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨272697763348, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨323197349140, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨181798509106, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨143643266299, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r164572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388274745106 417942208512 :=
  path (face J) hinv route12r164572 (by decide +kernel)

/-- Row (2,12), `t = 164623 + 177147z`: buyer `388395069202 + 417942208512z`. -/
def route12r164623 : Chain :=
  ⟨⟨388395069202, 417942208512⟩, 18,
    [⟨⟨215531670763, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨363709694386, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨76720013659, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨136391135419, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨71843890258, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r164623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388395069202 417942208512 :=
  path (face J) hinv route12r164623 (by decide +kernel)

/-- Row (2,12), `t = 164786 + 177147z`: buyer `388779634450 + 417942208512z`. -/
def route12r164786 : Chain :=
  ⟨⟨388779634450, 417942208512⟩, 18,
    [⟨⟨121356605899, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨115193965780, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨136526181652, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨143830051444, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r164786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388779634450 417942208512 :=
  path (face J) hinv route12r164786 (by decide +kernel)

/-- Row (2,12), `t = 164793 + 177147z`: buyer `388796149522 + 417942208512z`. -/
def route12r164793 : Chain :=
  ⟨⟨388796149522, 417942208512⟩, 18,
    [⟨⟨345596577355, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨287672322475, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r164793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388796149522 417942208512 :=
  path (face J) hinv route12r164793 (by decide +kernel)

/-- Row (2,12), `t = 164849 + 177147z`: buyer `388928270098 + 417942208512z`. -/
def route12r164849 : Chain :=
  ⟨⟨388928270098, 417942208512⟩, 18,
    [⟨⟨328158227890, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨287770079179, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨121403002132, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨287770079188, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r164849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388928270098 417942208512 :=
  path (face J) hinv route12r164849 (by decide +kernel)

/-- Row (2,12), `t = 164923 + 177147z`: buyer `389102858002 + 417942208512z`. -/
def route12r164923 : Chain :=
  ⟨⟨389102858002, 417942208512⟩, 18,
    [⟨⟨287899257691, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨1200934747, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨91093124530, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨80971666228, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r164923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 389102858002 417942208512 :=
  path (face J) hinv route12r164923 (by decide +kernel)

/-- Row (2,12), `t = 165302 + 177147z`: buyer `389997031186 + 417942208512z`. -/
def route12r165302 : Chain :=
  ⟨⟨389997031186, 417942208512⟩, 18,
    [⟨⟨36070107643, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨77036450644, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨144280430578, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r165302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 389997031186 417942208512 :=
  path (face J) hinv route12r165302 (by decide +kernel)

/-- Row (2,12), `t = 165395 + 177147z`: buyer `390216445714 + 417942208512z`. -/
def route12r165395 : Chain :=
  ⟨⟨390216445714, 417942208512⟩, 18,
    [⟨⟨5709614203, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨338729554, 362797056⟩, false, 11, 11⟩,
     ⟨⟨288723207124, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r165395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390216445714 417942208512 :=
  path (face J) hinv route12r165395 (by decide +kernel)

/-- Row (2,12), `t = 165493 + 177147z`: buyer `390447656722 + 417942208512z`. -/
def route12r165493 : Chain :=
  ⟨⟨390447656722, 417942208512⟩, 18,
    [⟨⟨137111934322, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨144447140683, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r165493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390447656722 417942208512 :=
  path (face J) hinv route12r165493 (by decide +kernel)

/-- Row (2,12), `t = 165497 + 177147z`: buyer `390457093906 + 417942208512z`. -/
def route12r165497 : Chain :=
  ⟨⟨390457093906, 417942208512⟩, 18,
    [⟨⟨137115248338, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨144450631819, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨19281831796, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨28922747698, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨243760441492, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r165497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 390457093906 417942208512 :=
  path (face J) hinv route12r165497 (by decide +kernel)

/-- Row (2,12), `t = 165763 + 177147z`: buyer `391084666642 + 417942208512z`. -/
def route12r165763 : Chain :=
  ⟨⟨391084666642, 417942208512⟩, 18,
    [⟨⟨329977687474, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨144682804180, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨162768154708, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r165763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391084666642 417942208512 :=
  path (face J) hinv route12r165763 (by decide +kernel)

/-- Row (2,12), `t = 165778 + 177147z`: buyer `391120056082 + 417942208512z`. -/
def route12r165778 : Chain :=
  ⟨⟨391120056082, 417942208512⟩, 18,
    [⟨⟨206022087154, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨30521790667, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨122087162827, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨5086965115, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨289391793202, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r165778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391120056082 417942208512 :=
  path (face J) hinv route12r165778 (by decide +kernel)

/-- Row (2,12), `t = 165793 + 177147z`: buyer `391155445522 + 417942208512z`. -/
def route12r165793 : Chain :=
  ⟨⟨391155445522, 417942208512⟩, 18,
    [⟨⟨36177247252, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨289417978036, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r165793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391155445522 417942208512 :=
  path (face J) hinv route12r165793 (by decide +kernel)

/-- Row (2,12), `t = 165805 + 177147z`: buyer `391183757074 + 417942208512z`. -/
def route12r165805 : Chain :=
  ⟨⟨391183757074, 417942208512⟩, 18,
    [⟨⟨154541731186, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨91580285044, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨144719462962, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨366321140596, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r165805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391183757074 417942208512 :=
  path (face J) hinv route12r165805 (by decide +kernel)

/-- Row (2,12), `t = 166066 + 177147z`: buyer `391799533330 + 417942208512z`. -/
def route12r166066 : Chain :=
  ⟨⟨391799533330, 417942208512⟩, 18,
    [⟨⟨232177501234, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨1612343755, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨289894542004, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r166066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 391799533330 417942208512 :=
  path (face J) hinv route12r166066 (by decide +kernel)

/-- Row (2,12), `t = 166186 + 177147z`: buyer `392082648850 + 417942208512z`. -/
def route12r166186 : Chain :=
  ⟨⟨392082648850, 417942208512⟩, 18,
    [⟨⟨290104020667, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r166186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392082648850 417942208512 :=
  path (face J) hinv route12r166186 (by decide +kernel)

/-- Row (2,12), `t = 166304 + 177147z`: buyer `392361045778 + 417942208512z`. -/
def route12r166304 : Chain :=
  ⟨⟨392361045778, 417942208512⟩, 18,
    [⟨⟨72577502002, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18144375499, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨275567702932, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r166304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392361045778 417942208512 :=
  path (face J) hinv route12r166304 (by decide +kernel)

/-- Row (2,12), `t = 166306 + 177147z`: buyer `392365764370 + 417942208512z`. -/
def route12r166306 : Chain :=
  ⟨⟨392365764370, 417942208512⟩, 18,
    [⟨⟨103339131355, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨290313499339, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨91857005650, 97844723712⟩, false, 27, 27⟩], 18⟩

theorem row12r166306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392365764370 417942208512 :=
  path (face J) hinv route12r166306 (by decide +kernel)

/-- Row (2,12), `t = 166312 + 177147z`: buyer `392379920146 + 417942208512z`. -/
def route12r166312 : Chain :=
  ⟨⟨392379920146, 417942208512⟩, 18,
    [⟨⟨163307234962, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨145161986635, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r166312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392379920146 417942208512 :=
  path (face J) hinv route12r166312 (by decide +kernel)

/-- Row (2,12), `t = 166339 + 177147z`: buyer `392443621138 + 417942208512z`. -/
def route12r166339 : Chain :=
  ⟨⟨392443621138, 417942208512⟩, 18,
    [⟨⟨91875232747, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨81666873460, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨290371105972, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r166339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392443621138 417942208512 :=
  path (face J) hinv route12r166339 (by decide +kernel)

/-- Row (2,12), `t = 166348 + 177147z`: buyer `392464854802 + 417942208512z`. -/
def route12r166348 : Chain :=
  ⟨⟨392464854802, 417942208512⟩, 18,
    [⟨⟨36298352107, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r166348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392464854802 417942208512 :=
  path (face J) hinv route12r166348 (by decide +kernel)

/-- Row (2,12), `t = 166401 + 177147z`: buyer `392589897490 + 417942208512z`. -/
def route12r166401 : Chain :=
  ⟨⟨392589897490, 417942208512⟩, 18,
    [⟨⟨163394626843, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨2553041044, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨145239668308, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r166401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 392589897490 417942208512 :=
  path (face J) hinv route12r166401 (by decide +kernel)

/-- Row (2,12), `t = 166737 + 177147z`: buyer `393382620946 + 417942208512z`. -/
def route12r166737 : Chain :=
  ⟨⟨393382620946, 417942208512⟩, 18,
    [⟨⟨349673440843, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨40931138836, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨291065876884, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r166737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 393382620946 417942208512 :=
  path (face J) hinv route12r166737 (by decide +kernel)

/-- Row (2,12), `t = 166942 + 177147z`: buyer `393866276626 + 417942208512z`. -/
def route12r166942 : Chain :=
  ⟨⟨393866276626, 417942208512⟩, 18,
    [⟨⟨18213983515, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨109283901076, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨368833166164, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨327851703307, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r166942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 393866276626 417942208512 :=
  path (face J) hinv route12r166942 (by decide +kernel)

/-- Row (2,12), `t = 167033 + 177147z`: buyer `394080972562 + 417942208512z`. -/
def route12r167033 : Chain :=
  ⟨⟨394080972562, 417942208512⟩, 18,
    [⟨⟨291582590923, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨369034216660, 391378894848⟩, false, 29, 29⟩,
     ⟨⟨276775662484, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r167033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394080972562 417942208512 :=
  path (face J) hinv route12r167033 (by decide +kernel)

/-- Row (2,12), `t = 167135 + 177147z`: buyer `394321620754 + 417942208512z`. -/
def route12r167135 : Chain :=
  ⟨⟨394321620754, 417942208512⟩, 18,
    [⟨⟨332708867506, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨246173046571, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨116836035796, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨291760647796, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r167135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394321620754 417942208512 :=
  path (face J) hinv route12r167135 (by decide +kernel)

/-- Row (2,12), `t = 167167 + 177147z`: buyer `394397118226 + 417942208512z`. -/
def route12r167167 : Chain :=
  ⟨⟨394397118226, 417942208512⟩, 18,
    [⟨⟨276997701691, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨1923595147, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨145908254386, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r167167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394397118226 417942208512 :=
  path (face J) hinv route12r167167 (by decide +kernel)

/-- Row (2,12), `t = 167227 + 177147z`: buyer `394538675986 + 417942208512z`. -/
def route12r167227 : Chain :=
  ⟨⟨394538675986, 417942208512⟩, 18,
    [⟨⟨51955710418, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨291921248107, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r167227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394538675986 417942208512 :=
  path (face J) hinv route12r167227 (by decide +kernel)

/-- Row (2,12), `t = 167242 + 177147z`: buyer `394574065426 + 417942208512z`. -/
def route12r167242 : Chain :=
  ⟨⟨394574065426, 417942208512⟩, 18,
    [⟨⟨291947432923, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨218960574706, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r167242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 394574065426 417942208512 :=
  path (face J) hinv route12r167242 (by decide +kernel)

/-- Row (2,12), `t = 167426 + 177147z`: buyer `395008175890 + 417942208512z`. -/
def route12r167426 : Chain :=
  ⟨⟨395008175890, 417942208512⟩, 18,
    [⟨⟨328802212756, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨54800368786, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨292268633563, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r167426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395008175890 417942208512 :=
  path (face J) hinv route12r167426 (by decide +kernel)

/-- Row (2,12), `t = 167533 + 177147z`: buyer `395260620562 + 417942208512z`. -/
def route12r167533 : Chain :=
  ⟨⟨395260620562, 417942208512⟩, 18,
    [⟨⟨78076171963, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨109670782132, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨292455418708, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r167533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395260620562 417942208512 :=
  path (face J) hinv route12r167533 (by decide +kernel)

/-- Row (2,12), `t = 167743 + 177147z`: buyer `395756072722 + 417942208512z`. -/
def route12r167743 : Chain :=
  ⟨⟨395756072722, 417942208512⟩, 18,
    [⟨⟨69488034715, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7720892722, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨146411003188, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r167743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395756072722 417942208512 :=
  path (face J) hinv route12r167743 (by decide +kernel)

/-- Row (2,12), `t = 167783 + 177147z`: buyer `395850444562 + 417942208512z`. -/
def route12r167783 : Chain :=
  ⟨⟨395850444562, 417942208512⟩, 18,
    [⟨⟨292891832587, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨9774085051, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨247127483755, 260919263232⟩, false, 30, 30⟩], 18⟩

theorem row12r167783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395850444562 417942208512 :=
  path (face J) hinv route12r167783 (by decide +kernel)

/-- Row (2,12), `t = 167806 + 177147z`: buyer `395904708370 + 417942208512z`. -/
def route12r167806 : Chain :=
  ⟨⟨395904708370, 417942208512⟩, 18,
    [⟨⟨334044597682, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨292931982667, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r167806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 395904708370 417942208512 :=
  path (face J) hinv route12r167806 (by decide +kernel)

/-- Row (2,12), `t = 168016 + 177147z`: buyer `396400160530 + 417942208512z`. -/
def route12r168016 : Chain :=
  ⟨⟨396400160530, 417942208512⟩, 18,
    [⟨⟨334462635442, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨139202251156, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨6874185259, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨146649285172, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r168016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396400160530 417942208512 :=
  path (face J) hinv route12r168016 (by decide +kernel)

/-- Row (2,12), `t = 168079 + 177147z`: buyer `396548796178 + 417942208512z`. -/
def route12r168079 : Chain :=
  ⟨⟨396548796178, 417942208512⟩, 18,
    [⟨⟨293408546635, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨293408546644, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r168079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396548796178 417942208512 :=
  path (face J) hinv route12r168079 (by decide +kernel)

/-- Row (2,12), `t = 168325 + 177147z`: buyer `397129182994 + 417942208512z`. -/
def route12r168325 : Chain :=
  ⟨⟨397129182994, 417942208512⟩, 18,
    [⟨⟨146918988955, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r168325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397129182994 417942208512 :=
  path (face J) hinv route12r168325 (by decide +kernel)

/-- Row (2,12), `t = 168352 + 177147z`: buyer `397192883986 + 417942208512z`. -/
def route12r168352 : Chain :=
  ⟨⟨397192883986, 417942208512⟩, 18,
    [⟨⟨104610471499, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨247965562162, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨55103458123, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨20663796907, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨293885110612, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r168352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397192883986 417942208512 :=
  path (face J) hinv route12r168352 (by decide +kernel)

/-- Row (2,12), `t = 168370 + 177147z`: buyer `397235351314 + 417942208512z`. -/
def route12r168370 : Chain :=
  ⟨⟨397235351314, 417942208512⟩, 18,
    [⟨⟨185994055666, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨293916532411, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r168370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397235351314 417942208512 :=
  path (face J) hinv route12r168370 (by decide +kernel)

/-- Row (2,12), `t = 168427 + 177147z`: buyer `397369831186 + 417942208512z`. -/
def route12r168427 : Chain :=
  ⟨⟨397369831186, 417942208512⟩, 18,
    [⟨⟨147008017387, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r168427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397369831186 417942208512 :=
  path (face J) hinv route12r168427 (by decide +kernel)

/-- Row (2,12), `t = 168643 + 177147z`: buyer `397879439122 + 417942208512z`. -/
def route12r168643 : Chain :=
  ⟨⟨397879439122, 417942208512⟩, 18,
    [⟨⟨73598274091, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨31049271883, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨372591262603, 391378894848⟩, true, 29, 29⟩], 18⟩

theorem row12r168643_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 397879439122 417942208512 :=
  path (face J) hinv route12r168643 (by decide +kernel)

/-- Row (2,12), `t = 168913 + 177147z`: buyer `398516449042 + 417942208512z`. -/
def route12r168913 : Chain :=
  ⟨⟨398516449042, 417942208512⟩, 18,
    [⟨⟨73716105844, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨110574158770, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨27643539691, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨331722476299, 347892350976⟩, true, 32, 32⟩], 18⟩

theorem row12r168913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398516449042 417942208512 :=
  path (face J) hinv route12r168913 (by decide +kernel)

/-- Row (2,12), `t = 168916 + 177147z`: buyer `398523526930 + 417942208512z`. -/
def route12r168916 : Chain :=
  ⟨⟨398523526930, 417942208512⟩, 18,
    [⟨⟨294869660338, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨3887441803, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨294869660347, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r168916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398523526930 417942208512 :=
  path (face J) hinv route12r168916 (by decide +kernel)

/-- Row (2,12), `t = 168967 + 177147z`: buyer `398643851026 + 417942208512z`. -/
def route12r168967 : Chain :=
  ⟨⟨398643851026, 417942208512⟩, 18,
    [⟨⟨373307090482, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨93326772619, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨294958688779, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r168967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398643851026 417942208512 :=
  path (face J) hinv route12r168967 (by decide +kernel)

/-- Row (2,12), `t = 168973 + 177147z`: buyer `398658006802 + 417942208512z`. -/
def route12r168973 : Chain :=
  ⟨⟨398658006802, 417942208512⟩, 18,
    [⟨⟨93330086635, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨55306718002, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨82960076980, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨82960076971, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨147484581355, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r168973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398658006802 417942208512 :=
  path (face J) hinv route12r168973 (by decide +kernel)

/-- Row (2,12), `t = 169023 + 177147z`: buyer `398775971602 + 417942208512z`. -/
def route12r169023 : Chain :=
  ⟨⟨398775971602, 417942208512⟩, 18,
    [⟨⟨354467530315, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨5834856466, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨295056445492, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r169023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398775971602 417942208512 :=
  path (face J) hinv route12r169023 (by decide +kernel)

/-- Row (2,12), `t = 169078 + 177147z`: buyer `398905732882 + 417942208512z`. -/
def route12r169078 : Chain :=
  ⟨⟨398905732882, 417942208512⟩, 18,
    [⟨⟨36894057067, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨83011628404, 86973087744⟩, false, 30, 30⟩], 18⟩

theorem row12r169078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 398905732882 417942208512 :=
  path (face J) hinv route12r169078 (by decide +kernel)

/-- Row (2,12), `t = 169158 + 177147z`: buyer `399094476562 + 417942208512z`. -/
def route12r169158 : Chain :=
  ⟨⟨399094476562, 417942208512⟩, 18,
    [⟨⟨354750645835, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨59125107700, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨147646054612, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1231773076, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨373729075444, 391378894848⟩, false, 29, 29⟩], 18⟩

theorem row12r169158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 399094476562 417942208512 :=
  path (face J) hinv route12r169158 (by decide +kernel)

/-- Row (2,12), `t = 169220 + 177147z`: buyer `399240752914 + 417942208512z`. -/
def route12r169220 : Chain :=
  ⟨⟨399240752914, 417942208512⟩, 18,
    [⟨⟨147700169812, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨432715339, 452984832⟩, false, 24, 24⟩,
     ⟨⟨31155504571, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨280399541140, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r169220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 399240752914 417942208512 :=
  path (face J) hinv route12r169220 (by decide +kernel)

/-- Row (2,12), `t = 169240 + 177147z`: buyer `399287938834 + 417942208512z`. -/
def route12r169240 : Chain :=
  ⟨⟨399287938834, 417942208512⟩, 18,
    [⟨⟨46738780219, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨110788219819, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨373910241970, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨295435252747, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r169240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 399287938834 417942208512 :=
  path (face J) hinv route12r169240 (by decide +kernel)

/-- Row (2,12), `t = 169587 + 177147z`: buyer `400106614546 + 417942208512z`. -/
def route12r169587 : Chain :=
  ⟨⟨400106614546, 417942208512⟩, 18,
    [⟨⟨296040995227, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r169587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 400106614546 417942208512 :=
  path (face J) hinv route12r169587 (by decide +kernel)

/-- Row (2,12), `t = 169601 + 177147z`: buyer `400139644690 + 417942208512z`. -/
def route12r169601 : Chain :=
  ⟨⟨400139644690, 417942208512⟩, 18,
    [⟨⟨55512268948, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨52693286923, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨148032717202, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r169601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 400139644690 417942208512 :=
  path (face J) hinv route12r169601 (by decide +kernel)

/-- Row (2,12), `t = 169804 + 177147z`: buyer `400618581778 + 417942208512z`. -/
def route12r169804 : Chain :=
  ⟨⟨400618581778, 417942208512⟩, 18,
    [⟨⟨74104950619, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r169804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 400618581778 417942208512 :=
  path (face J) hinv route12r169804 (by decide +kernel)

/-- Row (2,12), `t = 169837 + 177147z`: buyer `400696438546 + 417942208512z`. -/
def route12r169837 : Chain :=
  ⟨⟨400696438546, 417942208512⟩, 18,
    [⟨⟨296477409115, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r169837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 400696438546 417942208512 :=
  path (face J) hinv route12r169837 (by decide +kernel)

/-- Row (2,12), `t = 169921 + 177147z`: buyer `400894619410 + 417942208512z`. -/
def route12r169921 : Chain :=
  ⟨⟨400894619410, 417942208512⟩, 18,
    [⟨⟨211170828331, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨296624043316, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨74156011867, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨296624044171, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨166851024850, 173946175488⟩, true, 31, 31⟩], 18⟩

theorem row12r169921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 400894619410 417942208512 :=
  path (face J) hinv route12r169921 (by decide +kernel)

/-- Row (2,12), `t = 169991 + 177147z`: buyer `401059770130 + 417942208512z`. -/
def route12r169991 : Chain :=
  ⟨⟨401059770130, 417942208512⟩, 18,
    [⟨⟨375569460082, 391378894848⟩, true, 29, 29⟩,
     ⟨⟨74186560018, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r169991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 401059770130 417942208512 :=
  path (face J) hinv route12r169991 (by decide +kernel)

/-- Row (2,12), `t = 170092 + 177147z`: buyer `401298059026 + 417942208512z`. -/
def route12r170092 : Chain :=
  ⟨⟨401298059026, 417942208512⟩, 18,
    [⟨⟨105691669867, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨296922550843, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨27836489179, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨39634376203, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨296922551284, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r170092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 401298059026 417942208512 :=
  path (face J) hinv route12r170092 (by decide +kernel)

/-- Row (2,12), `t = 170463 + 177147z`: buyer `402173357842 + 417942208512z`. -/
def route12r170463 : Chain :=
  ⟨⟨402173357842, 417942208512⟩, 18,
    [⟨⟨357487429195, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨148785094747, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r170463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402173357842 417942208512 :=
  path (face J) hinv route12r170463 (by decide +kernel)

/-- Row (2,12), `t = 170486 + 177147z`: buyer `402227621650 + 417942208512z`. -/
def route12r170486 : Chain :=
  ⟨⟨402227621650, 417942208512⟩, 18,
    [⟨⟨125554362004, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨70624328626, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨148805169787, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r170486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402227621650 417942208512 :=
  path (face J) hinv route12r170486 (by decide +kernel)

/-- Row (2,12), `t = 170587 + 177147z`: buyer `402465910546 + 417942208512z`. -/
def route12r170587 : Chain :=
  ⟨⟨402465910546, 417942208512⟩, 18,
    [⟨⟨297786650779, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨167504991067, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r170587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402465910546 417942208512 :=
  path (face J) hinv route12r170587 (by decide +kernel)

/-- Row (2,12), `t = 170656 + 177147z`: buyer `402628701970 + 417942208512z`. -/
def route12r170656 : Chain :=
  ⟨⟨402628701970, 417942208512⟩, 18,
    [⟨⟨297907101019, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r170656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402628701970 417942208512 :=
  path (face J) hinv route12r170656 (by decide +kernel)

/-- Row (2,12), `t = 170759 + 177147z`: buyer `402871709458 + 417942208512z`. -/
def route12r170759 : Chain :=
  ⟨⟨402871709458, 417942208512⟩, 18,
    [⟨⟨149043451762, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨149043451771, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r170759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402871709458 417942208512 :=
  path (face J) hinv route12r170759 (by decide +kernel)

/-- Row (2,12), `t = 170771 + 177147z`: buyer `402900021010 + 417942208512z`. -/
def route12r170771 : Chain :=
  ⟨⟨402900021010, 417942208512⟩, 18,
    [⟨⟨339946892722, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨41921416603, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨41921416468, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨111790444276, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨37263481426, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r170771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402900021010 417942208512 :=
  path (face J) hinv route12r170771 (by decide +kernel)

/-- Row (2,12), `t = 170860 + 177147z`: buyer `403109998354 + 417942208512z`. -/
def route12r170860 : Chain :=
  ⟨⟨403109998354, 417942208512⟩, 18,
    [⟨⟨298263214738, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨125829793684, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨167773058299, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r170860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403109998354 417942208512 :=
  path (face J) hinv route12r170860 (by decide +kernel)

/-- Row (2,12), `t = 170884 + 177147z`: buyer `403166621458 + 417942208512z`. -/
def route12r170884 : Chain :=
  ⟨⟨403166621458, 417942208512⟩, 18,
    [⟨⟨335593249291, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨149152555243, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r170884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403166621458 417942208512 :=
  path (face J) hinv route12r170884 (by decide +kernel)

/-- Row (2,12), `t = 170929 + 177147z`: buyer `403272789778 + 417942208512z`. -/
def route12r170929 : Chain :=
  ⟨⟨403272789778, 417942208512⟩, 18,
    [⟨⟨298383664987, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r170929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403272789778 417942208512 :=
  path (face J) hinv route12r170929 (by decide +kernel)

/-- Row (2,12), `t = 171097 + 177147z`: buyer `403669151506 + 417942208512z`. -/
def route12r171097 : Chain :=
  ⟨⟨403669151506, 417942208512⟩, 18,
    [⟨⟨79737116347, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨394208155, 408146688⟩, false, 8, 8⟩,
     ⟨⟨74669233627, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨74669233780, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r171097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403669151506 417942208512 :=
  path (face J) hinv route12r171097 (by decide +kernel)

/-- Row (2,12), `t = 171157 + 177147z`: buyer `403810709266 + 417942208512z`. -/
def route12r171157 : Chain :=
  ⟨⟨403810709266, 417942208512⟩, 18,
    [⟨⟨149390837227, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r171157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403810709266 417942208512 :=
  path (face J) hinv route12r171157 (by decide +kernel)

/-- Row (2,12), `t = 171215 + 177147z`: buyer `403947548434 + 417942208512z`. -/
def route12r171215 : Chain :=
  ⟨⟨403947548434, 417942208512⟩, 18,
    [⟨⟨319168433332, 330225942528⟩, true, 24, 24⟩,
     ⟨⟨74720730619, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r171215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 403947548434 417942208512 :=
  path (face J) hinv route12r171215 (by decide +kernel)

/-- Row (2,12), `t = 171262 + 177147z`: buyer `404058435346 + 417942208512z`. -/
def route12r171262 : Chain :=
  ⟨⟨404058435346, 417942208512⟩, 18,
    [⟨⟨37370621035, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨31531461499, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r171262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404058435346 417942208512 :=
  path (face J) hinv route12r171262 (by decide +kernel)

/-- Row (2,12), `t = 171370 + 177147z`: buyer `404313239314 + 417942208512z`. -/
def route12r171370 : Chain :=
  ⟨⟨404313239314, 417942208512⟩, 18,
    [⟨⟨252410764852, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨2957938651, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨74788374772, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r171370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404313239314 417942208512 :=
  path (face J) hinv route12r171370 (by decide +kernel)

/-- Row (2,12), `t = 171419 + 177147z`: buyer `404428844818 + 417942208512z`. -/
def route12r171419 : Chain :=
  ⟨⟨404428844818, 417942208512⟩, 18,
    [⟨⟨21040244731, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨189362202571, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨299239036210, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r171419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404428844818 417942208512 :=
  path (face J) hinv route12r171419 (by decide +kernel)

/-- Row (2,12), `t = 171488 + 177147z`: buyer `404591636242 + 417942208512z`. -/
def route12r171488 : Chain :=
  ⟨⟨404591636242, 417942208512⟩, 18,
    [⟨⟨11839901563, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨74839871611, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r171488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404591636242 417942208512 :=
  path (face J) hinv route12r171488 (by decide +kernel)

/-- Row (2,12), `t = 171559 + 177147z`: buyer `404759146258 + 417942208512z`. -/
def route12r171559 : Chain :=
  ⟨⟨404759146258, 417942208512⟩, 18,
    [⟨⟨168459428242, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨299483427988, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r171559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 404759146258 417942208512 :=
  path (face J) hinv route12r171559 (by decide +kernel)

/-- Row (2,12), `t = 171856 + 177147z`: buyer `405459857170 + 417942208512z`. -/
def route12r171856 : Chain :=
  ⟨⟨405459857170, 417942208512⟩, 18,
    [⟨⟨225001415764, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨75000471922, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r171856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 405459857170 417942208512 :=
  path (face J) hinv route12r171856 (by decide +kernel)

/-- Row (2,12), `t = 171873 + 177147z`: buyer `405499965202 + 417942208512z`. -/
def route12r171873 : Chain :=
  ⟨⟨405499965202, 417942208512⟩, 18,
    [⟨⟨94931861995, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨300031563835, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r171873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 405499965202 417942208512 :=
  path (face J) hinv route12r171873 (by decide +kernel)

/-- Row (2,12), `t = 171980 + 177147z`: buyer `405752409874 + 417942208512z`. -/
def route12r171980 : Chain :=
  ⟨⟨405752409874, 417942208512⟩, 18,
    [⟨⟨284972885947, 293534171136⟩, true, 27, 27⟩,
     ⟨⟨56290940434, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨300218348980, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r171980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 405752409874 417942208512 :=
  path (face J) hinv route12r171980 (by decide +kernel)

/-- Row (2,12), `t = 172097 + 177147z`: buyer `406028447506 + 417942208512z`. -/
def route12r172097 : Chain :=
  ⟨⟨406028447506, 417942208512⟩, 18,
    [⟨⟨342586502578, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨75105647668, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1409821003, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨56329235659, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨126740780443, 130459631616⟩, false, 29, 29⟩], 18⟩

theorem row12r172097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406028447506 417942208512 :=
  path (face J) hinv route12r172097 (by decide +kernel)

/-- Row (2,12), `t = 172105 + 177147z`: buyer `406047321874 + 417942208512z`. -/
def route12r172105 : Chain :=
  ⟨⟨406047321874, 417942208512⟩, 18,
    [⟨⟨190120008043, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨63373335922, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨106942504564, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨160413756850, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨300436555924, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r172105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406047321874 417942208512 :=
  path (face J) hinv route12r172105 (by decide +kernel)

/-- Row (2,12), `t = 172253 + 177147z`: buyer `406396497682 + 417942208512z`. -/
def route12r172253 : Chain :=
  ⟨⟨406396497682, 417942208512⟩, 18,
    [⟨⟨169140888523, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨300694912948, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r172253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406396497682 417942208512 :=
  path (face J) hinv route12r172253 (by decide +kernel)

/-- Row (2,12), `t = 172261 + 177147z`: buyer `406415372050 + 417942208512z`. -/
def route12r172261 : Chain :=
  ⟨⟨406415372050, 417942208512⟩, 18,
    [⟨⟨84574371988, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨56382914674, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨75177219547, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r172261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406415372050 417942208512 :=
  path (face J) hinv route12r172261 (by decide +kernel)

/-- Row (2,12), `t = 172315 + 177147z`: buyer `406542774034 + 417942208512z`. -/
def route12r172315 : Chain :=
  ⟨⟨406542774034, 417942208512⟩, 18,
    [⟨⟨169201768267, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨150401571796, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r172315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406542774034 417942208512 :=
  path (face J) hinv route12r172315 (by decide +kernel)

/-- Row (2,12), `t = 172475 + 177147z`: buyer `406920261394 + 417942208512z`. -/
def route12r172475 : Chain :=
  ⟨⟨406920261394, 417942208512⟩, 18,
    [⟨⟨301082448475, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨15877394731, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨107172414523, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r172475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 406920261394 417942208512 :=
  path (face J) hinv route12r172475 (by decide +kernel)

/-- Row (2,12), `t = 172675 + 177147z`: buyer `407392120594 + 417942208512z`. -/
def route12r172675 : Chain :=
  ⟨⟨407392120594, 417942208512⟩, 18,
    [⟨⟨343737101746, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨254332895275, 260919263232⟩, true, 30, 30⟩,
     ⟨⟨397843867, 408146688⟩, false, 8, 8⟩,
     ⟨⟨23843708875, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨75357894898, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r172675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 407392120594 417942208512 :=
  path (face J) hinv route12r172675 (by decide +kernel)

/-- Row (2,12), `t = 172720 + 177147z`: buyer `407498288914 + 417942208512z`. -/
def route12r172720 : Chain :=
  ⟨⟨407498288914, 417942208512⟩, 18,
    [⟨⟨343826681266, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨226132600564, 231928233984⟩, true, 33, 33⟩,
     ⟨⟨301510134091, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r172720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 407498288914 417942208512 :=
  path (face J) hinv route12r172720 (by decide +kernel)

/-- Row (2,12), `t = 172792 + 177147z`: buyer `407668158226 + 417942208512z`. -/
def route12r172792 : Chain :=
  ⟨⟨407668158226, 417942208512⟩, 18,
    [⟨⟨150817910644, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨226226865970, 231928233984⟩, false, 33, 33⟩], 18⟩

theorem row12r172792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 407668158226 417942208512 :=
  path (face J) hinv route12r172792 (by decide +kernel)

/-- Row (2,12), `t = 172909 + 177147z`: buyer `407944195858 + 417942208512z`. -/
def route12r172909 : Chain :=
  ⟨⟨407944195858, 417942208512⟩, 18,
    [⟨⟨95504082427, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨113190023611, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨63669388276, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨301840062994, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r172909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 407944195858 417942208512 :=
  path (face J) hinv route12r172909 (by decide +kernel)

/-- Row (2,12), `t = 173080 + 177147z`: buyer `408347635474 + 417942208512z`. -/
def route12r173080 : Chain :=
  ⟨⟨408347635474, 417942208512⟩, 18,
    [⟨⟨215096696875, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨204173817778, 208971104256⟩, false, 17, 17⟩,
     ⟨⟨169952945707, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨226603927666, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨151069285099, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨75534642523, 77309411328⟩, false, 33, 33⟩], 18⟩

theorem row12r173080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408347635474 417942208512 :=
  path (face J) hinv route12r173080 (by decide +kernel)

/-- Row (2,12), `t = 173147 + 177147z`: buyer `408505708306 + 417942208512z`. -/
def route12r173147 : Chain :=
  ⟨⟨408505708306, 417942208512⟩, 18,
    [⟨⟨40346242795, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨151127764507, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r173147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408505708306 417942208512 :=
  path (face J) hinv route12r173147 (by decide +kernel)

/-- Row (2,12), `t = 173161 + 177147z`: buyer `408538738450 + 417942208512z`. -/
def route12r173161 : Chain :=
  ⟨⟨408538738450, 417942208512⟩, 18,
    [⟨⟨56677494034, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨37784996020, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨170032482226, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨255048723163, 260919263232⟩, true, 30, 30⟩], 18⟩

theorem row12r173161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408538738450 417942208512 :=
  path (face J) hinv route12r173161 (by decide +kernel)

/-- Row (2,12), `t = 173170 + 177147z`: buyer `408559972114 + 417942208512z`. -/
def route12r173170 : Chain :=
  ⟨⟨408559972114, 417942208512⟩, 18,
    [⟨⟨215208544978, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨226721758996, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨3362633515, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨40351602187, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨151147839547, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r173170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408559972114 417942208512 :=
  path (face J) hinv route12r173170 (by decide +kernel)

/-- Row (2,12), `t = 173182 + 177147z`: buyer `408588283666 + 417942208512z`. -/
def route12r173182 : Chain :=
  ⟨⟨408588283666, 417942208512⟩, 18,
    [⟨⟨215223458059, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨7971239179, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨302316626962, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r173182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408588283666 417942208512 :=
  path (face J) hinv route12r173182 (by decide +kernel)

/-- Row (2,12), `t = 173266 + 177147z`: buyer `408786464530 + 417942208512z`. -/
def route12r173266 : Chain :=
  ⟨⟨408786464530, 417942208512⟩, 18,
    [⟨⟨85067792443, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1261686619, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨302463262027, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r173266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408786464530 417942208512 :=
  path (face J) hinv route12r173266 (by decide +kernel)

/-- Row (2,12), `t = 173345 + 177147z`: buyer `408972848914 + 417942208512z`. -/
def route12r173345 : Chain :=
  ⟨⟨408972848914, 417942208512⟩, 18,
    [⟨⟨37825146100, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨170213157460, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r173345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 408972848914 417942208512 :=
  path (face J) hinv route12r173345 (by decide +kernel)

/-- Row (2,12), `t = 173420 + 177147z`: buyer `409149796114 + 417942208512z`. -/
def route12r173420 : Chain :=
  ⟨⟨409149796114, 417942208512⟩, 18,
    [⟨⟨80819712811, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨151366046491, 154618822656⟩, true, 34, 34⟩], 18⟩

theorem row12r173420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409149796114 417942208512 :=
  path (face J) hinv route12r173420 (by decide +kernel)

/-- Row (2,12), `t = 173539 + 177147z`: buyer `409430552338 + 417942208512z`. -/
def route12r173539 : Chain :=
  ⟨⟨409430552338, 417942208512⟩, 18,
    [⟨⟨340807304242, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨113602434868, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨302939825995, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r173539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409430552338 417942208512 :=
  path (face J) hinv route12r173539 (by decide +kernel)

/-- Row (2,12), `t = 173595 + 177147z`: buyer `409562672914 + 417942208512z`. -/
def route12r173595 : Chain :=
  ⟨⟨409562672914, 417942208512⟩, 18,
    [⟨⟨364055709259, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨113639093236, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨14204886571, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨303037582708, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r173595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409562672914 417942208512 :=
  path (face J) hinv route12r173595 (by decide +kernel)

/-- Row (2,12), `t = 173657 + 177147z`: buyer `409708949266 + 417942208512z`. -/
def route12r173657 : Chain :=
  ⟨⟨409708949266, 417942208512⟩, 18,
    [⟨⟨151572906667, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨355650130, 362797056⟩, false, 11, 11⟩,
     ⟨⟨151572906676, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r173657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409708949266 417942208512 :=
  path (face J) hinv route12r173657 (by decide +kernel)

/-- Row (2,12), `t = 173716 + 177147z`: buyer `409848147730 + 417942208512z`. -/
def route12r173716 : Chain :=
  ⟨⟨409848147730, 417942208512⟩, 18,
    [⟨⟨255866180914, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨151624403506, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨71962363387, 73383542784⟩, false, 25, 25⟩], 18⟩

theorem row12r173716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 409848147730 417942208512 :=
  path (face J) hinv route12r173716 (by decide +kernel)

/-- Row (2,12), `t = 173930 + 177147z`: buyer `410353037074 + 417942208512z`. -/
def route12r173930 : Chain :=
  ⟨⟨410353037074, 417942208512⟩, 18,
    [⟨⟨85393793620, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨151811188660, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r173930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 410353037074 417942208512 :=
  path (face J) hinv route12r173930 (by decide +kernel)

/-- Row (2,12), `t = 173993 + 177147z`: buyer `410501672722 + 417942208512z`. -/
def route12r173993 : Chain :=
  ⟨⟨410501672722, 417942208512⟩, 18,
    [⟨⟨27028916722, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨27028916731, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨303732353620, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r173993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 410501672722 417942208512 :=
  path (face J) hinv route12r173993 (by decide +kernel)

/-- Row (2,12), `t = 174011 + 177147z`: buyer `410544140050 + 417942208512z`. -/
def route12r174011 : Chain :=
  ⟨⟨410544140050, 417942208512⟩, 18,
    [⟨⟨170867123659, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨96112757044, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨28477853938, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨303763775419, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r174011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 410544140050 417942208512 :=
  path (face J) hinv route12r174011 (by decide +kernel)

/-- Row (2,12), `t = 174266 + 177147z`: buyer `411145760530 + 417942208512z`. -/
def route12r174266 : Chain :=
  ⟨⟨411145760530, 417942208512⟩, 18,
    [⟨⟨346904235442, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨304208917579, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨152104459186, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨304208917588, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r174266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411145760530 417942208512 :=
  path (face J) hinv route12r174266 (by decide +kernel)

/-- Row (2,12), `t = 174284 + 177147z`: buyer `411188227858 + 417942208512z`. -/
def route12r174284 : Chain :=
  ⟨⟨411188227858, 417942208512⟩, 18,
    [⟨⟨64175696587, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨28522531819, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨118978075, 120932352⟩, false, 11, 11⟩,
     ⟨⟨304240339387, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r174284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411188227858 417942208512 :=
  path (face J) hinv route12r174284 (by decide +kernel)

/-- Row (2,12), `t = 174289 + 177147z`: buyer `411200024338 + 417942208512z`. -/
def route12r174289 : Chain :=
  ⟨⟨411200024338, 417942208512⟩, 18,
    [⟨⟨304249067668, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨128355075442, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨171140100562, 173946175488⟩, false, 31, 31⟩], 18⟩

theorem row12r174289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411200024338 417942208512 :=
  path (face J) hinv route12r174289 (by decide +kernel)

/-- Row (2,12), `t = 174335 + 177147z`: buyer `411308551954 + 417942208512z`. -/
def route12r174335 : Chain :=
  ⟨⟨411308551954, 417942208512⟩, 18,
    [⟨⟨24072928507, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨216656356555, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨91401900427, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨228247025851, 231928233984⟩, false, 33, 33⟩,
     ⟨⟨304329367819, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r174335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411308551954 417942208512 :=
  path (face J) hinv route12r174335 (by decide +kernel)

/-- Row (2,12), `t = 174391 + 177147z`: buyer `411440672530 + 417942208512z`. -/
def route12r174391 : Chain :=
  ⟨⟨411440672530, 417942208512⟩, 18,
    [⟨⟨347153067442, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨304427124523, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨7135010731, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨304427124532, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r174391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411440672530 417942208512 :=
  path (face J) hinv route12r174391 (by decide +kernel)

/-- Row (2,12), `t = 174409 + 177147z`: buyer `411483139858 + 417942208512z`. -/
def route12r174409 : Chain :=
  ⟨⟨411483139858, 417942208512⟩, 18,
    [⟨⟨243841860658, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨304458546331, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r174409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411483139858 417942208512 :=
  path (face J) hinv route12r174409 (by decide +kernel)

/-- Row (2,12), `t = 174419 + 177147z`: buyer `411506732818 + 417942208512z`. -/
def route12r174419 : Chain :=
  ⟨⟨411506732818, 417942208512⟩, 18,
    [⟨⟨304476002875, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨91445940658, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨5080330027, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨108380374075, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r174419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411506732818 417942208512 :=
  path (face J) hinv route12r174419 (by decide +kernel)

/-- Row (2,12), `t = 174682 + 177147z`: buyer `412127227666 + 417942208512z`. -/
def route12r174682 : Chain :=
  ⟨⟨412127227666, 417942208512⟩, 18,
    [⟨⟨38116888786, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨304935110299, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r174682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 412127227666 417942208512 :=
  path (face J) hinv route12r174682 (by decide +kernel)

/-- Row (2,12), `t = 174756 + 177147z`: buyer `412301815570 + 417942208512z`. -/
def route12r174756 : Chain :=
  ⟨⟨412301815570, 417942208512⟩, 18,
    [⟨⟨366490502731, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨85799331028, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1787486068, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨305064288811, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r174756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 412301815570 417942208512 :=
  path (face J) hinv route12r174756 (by decide +kernel)

/-- Row (2,12), `t = 174785 + 177147z`: buyer `412370235154 + 417942208512z`. -/
def route12r174785 : Chain :=
  ⟨⟨412370235154, 417942208512⟩, 18,
    [⟨⟨152557456411, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r174785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 412370235154 417942208512 :=
  path (face J) hinv route12r174785 (by decide +kernel)

/-- Row (2,12), `t = 174937 + 177147z`: buyer `412728848146 + 417942208512z`. -/
def route12r174937 : Chain :=
  ⟨⟨412728848146, 417942208512⟩, 18,
    [⟨⟨348239965618, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨193248441010, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨152690126194, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨503251147, 509607936⟩, true, 21, 21⟩,
     ⟨⟨305380252468, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r174937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 412728848146 417942208512 :=
  path (face J) hinv route12r174937 (by decide +kernel)

/-- Row (2,12), `t = 174999 + 177147z`: buyer `412875124498 + 417942208512z`. -/
def route12r174999 : Chain :=
  ⟨⟨412875124498, 417942208512⟩, 18,
    [⟨⟨367000110667, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨24164616340, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨152744241556, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r174999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 412875124498 417942208512 :=
  path (face J) hinv route12r174999 (by decide +kernel)

/-- Row (2,12), `t = 175391 + 177147z`: buyer `413799968530 + 417942208512z`. -/
def route12r175391 : Chain :=
  ⟨⟨413799968530, 417942208512⟩, 18,
    [⟨⟨349143723442, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨87285930859, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨306172780084, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨448495282, 452984832⟩, false, 24, 24⟩,
     ⟨⟨119733787, 120932352⟩, false, 11, 11⟩,
     ⟨⟨108984353851, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r175391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 413799968530 417942208512 :=
  path (face J) hinv route12r175391 (by decide +kernel)

/-- Row (2,12), `t = 175453 + 177147z`: buyer `413946244882 + 417942208512z`. -/
def route12r175453 : Chain :=
  ⟨⟨413946244882, 417942208512⟩, 18,
    [⟨⟨122650739218, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨153140505355, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨1277611867, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨306281010610, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨129212301403, 130459631616⟩, true, 29, 29⟩], 18⟩

theorem row12r175453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 413946244882 417942208512 :=
  path (face J) hinv route12r175453 (by decide +kernel)

/-- Row (2,12), `t = 175781 + 177147z`: buyer `414720093970 + 417942208512z`. -/
def route12r175781 : Chain :=
  ⟨⟨414720093970, 417942208512⟩, 18,
    [⟨⟨76713396436, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6068149588, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨86302570996, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨291271177108, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r175781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 414720093970 417942208512 :=
  path (face J) hinv route12r175781 (by decide +kernel)

/-- Row (2,12), `t = 175825 + 177147z`: buyer `414823902994 + 417942208512z`. -/
def route12r175825 : Chain :=
  ⟨⟨414823902994, 417942208512⟩, 18,
    [⟨⟨306930394603, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r175825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 414823902994 417942208512 :=
  path (face J) hinv route12r175825 (by decide +kernel)

/-- Row (2,12), `t = 175877 + 177147z`: buyer `414946586386 + 417942208512z`. -/
def route12r175877 : Chain :=
  ⟨⟨414946586386, 417942208512⟩, 18,
    [⟨⟨153510584347, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨109286343739, 110075314176⟩, false, 24, 24⟩], 18⟩

theorem row12r175877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 414946586386 417942208512 :=
  path (face J) hinv route12r175877 (by decide +kernel)

/-- Row (2,12), `t = 175904 + 177147z`: buyer `415010287378 + 417942208512z`. -/
def route12r175904 : Chain :=
  ⟨⟨415010287378, 417942208512⟩, 18,
    [⟨⟨307068301387, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨120083995, 120932352⟩, false, 11, 11⟩,
     ⟨⟨345451839067, 347892350976⟩, false, 32, 32⟩], 18⟩

theorem row12r175904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415010287378 417942208512 :=
  path (face J) hinv route12r175904 (by decide +kernel)

/-- Row (2,12), `t = 176061 + 177147z`: buyer `415380696850 + 417942208512z`. -/
def route12r176061 : Chain :=
  ⟨⟨415380696850, 417942208512⟩, 18,
    [⟨⟨350477462962, 352638738432⟩, false, 13, 13⟩,
     ⟨⟨246151524052, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨153671184658, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r176061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415380696850 417942208512 :=
  path (face J) hinv route12r176061 (by decide +kernel)

/-- Row (2,12), `t = 176068 + 177147z`: buyer `415397211922 + 417942208512z`. -/
def route12r176068 : Chain :=
  ⟨⟨415397211922, 417942208512⟩, 18,
    [⟨⟨153677294452, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨345773912626, 347892350976⟩, false, 32, 32⟩,
     ⟨⟨76838647186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨57628985419, 57982058496⟩, false, 31, 31⟩], 18⟩

theorem row12r176068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415397211922 417942208512 :=
  path (face J) hinv route12r176068 (by decide +kernel)

/-- Row (2,12), `t = 176131 + 177147z`: buyer `415545847570 + 417942208512z`. -/
def route12r176131 : Chain :=
  ⟨⟨415545847570, 417942208512⟩, 18,
    [⟨⟨345897635851, 347892350976⟩, true, 32, 32⟩,
     ⟨⟨307464565492, 309237645312⟩, false, 35, 35⟩,
     ⟨⟨307464565204, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r176131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415545847570 417942208512 :=
  path (face J) hinv route12r176131 (by decide +kernel)

/-- Row (2,12), `t = 176264 + 177147z`: buyer `415859633938 + 417942208512z`. -/
def route12r176264 : Chain :=
  ⟨⟨415859633938, 417942208512⟩, 18,
    [⟨⟨259619122162, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨64904780539, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨307696737394, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r176264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415859633938 417942208512 :=
  path (face J) hinv route12r176264 (by decide +kernel)

/-- Row (2,12), `t = 176311 + 177147z`: buyer `415970520850 + 417942208512z`. -/
def route12r176311 : Chain :=
  ⟨⟨415970520850, 417942208512⟩, 18,
    [⟨⟨38472347899, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r176311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415970520850 417942208512 :=
  path (face J) hinv route12r176311 (by decide +kernel)

/-- Row (2,12), `t = 176473 + 177147z`: buyer `416352726802 + 417942208512z`. -/
def route12r176473 : Chain :=
  ⟨⟨416352726802, 417942208512⟩, 18,
    [⟨⟨194945218219, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨38507697298, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨308061579403, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r176473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416352726802 417942208512 :=
  path (face J) hinv route12r176473 (by decide +kernel)

/-- Row (2,12), `t = 176482 + 177147z`: buyer `416373960466 + 417942208512z`. -/
def route12r176482 : Chain :=
  ⟨⟨416373960466, 417942208512⟩, 18,
    [⟨⟨219324555307, 220150628352⟩, true, 25, 25⟩,
     ⟨⟨97477579828, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨43323368788, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨19254830644, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r176482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416373960466 417942208512 :=
  path (face J) hinv route12r176482 (by decide +kernel)

/-- Row (2,12), `t = 176537 + 177147z`: buyer `416503721746 + 417942208512z`. -/
def route12r176537 : Chain :=
  ⟨⟨416503721746, 417942208512⟩, 18,
    [⟨⟨77043325339, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨97507958635, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨308173301362, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r176537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416503721746 417942208512 :=
  path (face J) hinv route12r176537 (by decide +kernel)

/-- Row (2,12), `t = 176614 + 177147z`: buyer `416685387538 + 417942208512z`. -/
def route12r176614 : Chain :=
  ⟨⟨416685387538, 417942208512⟩, 18,
    [⟨⟨109744299595, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨36581433211, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨86711545387, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨154153858420, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r176614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416685387538 417942208512 :=
  path (face J) hinv route12r176614 (by decide +kernel)

/-- Row (2,12), `t = 176673 + 177147z`: buyer `416824586002 + 417942208512z`. -/
def route12r176673 : Chain :=
  ⟨⟨416824586002, 417942208512⟩, 18,
    [⟨⟨370510743115, 371504185344⟩, true, 21, 21⟩,
     ⟨⟨154205355259, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r176673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416824586002 417942208512 :=
  path (face J) hinv route12r176673 (by decide +kernel)

/-- Row (2,12), `t = 176677 + 177147z`: buyer `416834023186 + 417942208512z`. -/
def route12r176677 : Chain :=
  ⟨⟨416834023186, 417942208512⟩, 18,
    [⟨⟨247012754482, 247669456896⟩, true, 22, 22⟩,
     ⟨⟨19276105780, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨308417693140, 309237645312⟩, false, 35, 35⟩], 18⟩

theorem row12r176677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 416834023186 417942208512 :=
  path (face J) hinv route12r176677 (by decide +kernel)

/-- Row (2,12), `t = 176752 + 177147z`: buyer `417010970386 + 417942208512z`. -/
def route12r176752 : Chain :=
  ⟨⟨417010970386, 417942208512⟩, 18,
    [⟨⟨154274308651, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨260337895858, 260919263232⟩, false, 30, 30⟩,
     ⟨⟨65084473963, 65229815808⟩, false, 28, 28⟩], 18⟩

theorem row12r176752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417010970386 417942208512 :=
  path (face J) hinv route12r176752 (by decide +kernel)

/-- Row (2,12), `t = 176797 + 177147z`: buyer `417117138706 + 417942208512z`. -/
def route12r176797 : Chain :=
  ⟨⟨417117138706, 417942208512⟩, 18,
    [⟨⟨308627171803, 309237645312⟩, true, 35, 35⟩], 18⟩

theorem row12r176797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417117138706 417942208512 :=
  path (face J) hinv route12r176797 (by decide +kernel)

/-- Row (2,12), `t = 176810 + 177147z`: buyer `417147809554 + 417942208512z`. -/
def route12r176810 : Chain :=
  ⟨⟨417147809554, 417942208512⟩, 18,
    [⟨⟨77162466331, 77309411328⟩, true, 33, 33⟩], 18⟩

theorem row12r176810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417147809554 417942208512 :=
  path (face J) hinv route12r176810 (by decide +kernel)

/-- Row (2,12), `t = 176857 + 177147z`: buyer `417258696466 + 417942208512z`. -/
def route12r176857 : Chain :=
  ⟨⟨417258696466, 417942208512⟩, 18,
    [⟨⟨97684706260, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨154365955570, 154618822656⟩, false, 34, 34⟩], 18⟩

theorem row12r176857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417258696466 417942208512 :=
  path (face J) hinv route12r176857 (by decide +kernel)

/-- Row (2,12), `t = 177075 + 177147z`: buyer `417773022994 + 417942208512z`. -/
def route12r177075 : Chain :=
  ⟨⟨417773022994, 417942208512⟩, 18,
    [⟨⟨309112464043, 309237645312⟩, true, 35, 35⟩,
     ⟨⟨24451278868, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨293415346738, 293534171136⟩, false, 27, 27⟩], 18⟩

theorem row12r177075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 417773022994 417942208512 :=
  path (face J) hinv route12r177075 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row12B
