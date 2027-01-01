import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-59049 line on row (2,9): 262 new classes

Formalizes the 262 new exact face-price Bottom-helper paths of
n-03a04713a0 on row (2,9) (t mod 59049 listed in the findings
note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 262 whole ternary progressions only (each 1/59049
of its row parameter, not lifts of the 815 mod-19683 classes,
whose 2445 lifts are excluded; parents t=5029, 6761, 13742,
14972, 17631, 18090 mod
19683 have all three lifts paid by separate certificates, no
mod-19683 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary59049Row9
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9), `t = 180 + 59049z`: buyer `53325586 + 17414258688z`. -/
def route9r180 : Chain :=
  ⟨⟨53325586, 17414258688⟩, 15,
    [⟨⟨14795956, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6242068, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1849483, 603979776⟩, true, 26, 26⟩,
     ⟨⟨11850130, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53325586 17414258688 :=
  path (face J) hinv route9r180 (by decide +kernel)

/-- Row (2,9), `t = 300 + 59049z`: buyer `88715026 + 17414258688z`. -/
def route9r300 : Chain :=
  ⟨⟨88715026, 17414258688⟩, 15,
    [⟨⟨78857803, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨182539, 35831808⟩, true, 14, 14⟩,
     ⟨⟨324523, 63700992⟩, true, 18, 18⟩,
     ⟨⟨12307636, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨46730548, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88715026 17414258688 :=
  path (face J) hinv route9r300 (by decide +kernel)

/-- Row (2,9), `t = 678 + 59049z`: buyer `200191762 + 17414258688z`. -/
def route9r678 : Chain :=
  ⟨⟨200191762, 17414258688⟩, 15,
    [⟨⟨177948235, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨111092203, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200191762 17414258688 :=
  path (face J) hinv route9r678 (by decide +kernel)

/-- Row (2,9), `t = 746 + 59049z`: buyer `220245778 + 17414258688z`. -/
def route9r746 : Chain :=
  ⟨⟨220245778, 17414258688⟩, 15,
    [⟨⟨51561883, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨61110379, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 220245778 17414258688 :=
  path (face J) hinv route9r746 (by decide +kernel)

/-- Row (2,9), `t = 774 + 59049z`: buyer `228503314 + 17414258688z`. -/
def route9r774 : Chain :=
  ⟨⟨228503314, 17414258688⟩, 15,
    [⟨⟨63401554, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨15045490, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨11887732, 905969664⟩, false, 25, 25⟩,
     ⟨⟨53494795, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨50778514, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 228503314 17414258688 :=
  path (face J) hinv route9r774 (by decide +kernel)

/-- Row (2,9), `t = 786 + 59049z`: buyer `232042258 + 17414258688z`. -/
def route9r786 : Chain :=
  ⟨⟨232042258, 17414258688⟩, 15,
    [⟨⟨206259787, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6790420, 509607936⟩, true, 21, 21⟩,
     ⟨⟨32191732, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨144862795, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨122228020, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 232042258 17414258688 :=
  path (face J) hinv route9r786 (by decide +kernel)

/-- Row (2,9), `t = 874 + 59049z`: buyer `257994514 + 17414258688z`. -/
def route9r874 : Chain :=
  ⟨⟨257994514, 17414258688⟩, 15,
    [⟨⟨143168626, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2516635, 169869312⟩, false, 21, 21⟩,
     ⟨⟨35792155, 2415919104⟩, true, 28, 28⟩], 15⟩

theorem row9r874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 257994514 17414258688 :=
  path (face J) hinv route9r874 (by decide +kernel)

/-- Row (2,9), `t = 1017 + 59049z`: buyer `300166930 + 17414258688z`. -/
def route9r1017 : Chain :=
  ⟨⟨300166930, 17414258688⟩, 15,
    [⟨⟨281089108, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨205876, 11943936⟩, true, 14, 14⟩,
     ⟨⟨41643028, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨124928434, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨66703762, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r1017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 300166930 17414258688 :=
  path (face J) hinv route9r1017 (by decide +kernel)

/-- Row (2,9), `t = 1272 + 59049z`: buyer `375369490 + 17414258688z`. -/
def route9r1272 : Chain :=
  ⟨⟨375369490, 17414258688⟩, 15,
    [⟨⟨333661771, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨187684786, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨208303435, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨104151700, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨197725492, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r1272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 375369490 17414258688 :=
  path (face J) hinv route9r1272 (by decide +kernel)

/-- Row (2,9), `t = 2033 + 59049z`: buyer `599797522 + 17414258688z`. -/
def route9r2033 : Chain :=
  ⟨⟨599797522, 17414258688⟩, 15,
    [⟨⟨355435570, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3291067, 95551488⟩, true, 17, 17⟩,
     ⟨⟨332845012, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r2033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 599797522 17414258688 :=
  path (face J) hinv route9r2033 (by decide +kernel)

/-- Row (2,9), `t = 2730 + 59049z`: buyer `805351186 + 17414258688z`. -/
def route9r2730 : Chain :=
  ⟨⟨805351186, 17414258688⟩, 15,
    [⟨⟨715867723, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨223456276, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨111728404, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨10474516, 226492416⟩, false, 23, 23⟩,
     ⟨⟨424217908, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r2730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 805351186 17414258688 :=
  path (face J) hinv route9r2730 (by decide +kernel)

/-- Row (2,9), `t = 2781 + 59049z`: buyer `820391698 + 17414258688z`. -/
def route9r2781 : Chain :=
  ⟨⟨820391698, 17414258688⟩, 15,
    [⟨⟨768249748, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨72023410, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨227629531, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨512166322, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨182309266, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r2781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 820391698 17414258688 :=
  path (face J) hinv route9r2781 (by decide +kernel)

/-- Row (2,9), `t = 3135 + 59049z`: buyer `924790546 + 17414258688z`. -/
def route9r3135 : Chain :=
  ⟨⟨924790546, 17414258688⟩, 15,
    [⟨⟨822036043, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨513193051, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r3135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 924790546 17414258688 :=
  path (face J) hinv route9r3135 (by decide +kernel)

/-- Row (2,9), `t = 3476 + 59049z`: buyer `1025355538 + 17414258688z`. -/
def route9r3476 : Chain :=
  ⟨⟨1025355538, 17414258688⟩, 15,
    [⟨⟨284499739, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r3476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1025355538 17414258688 :=
  path (face J) hinv route9r3476 (by decide +kernel)

/-- Row (2,9), `t = 3545 + 59049z`: buyer `1045704466 + 17414258688z`. -/
def route9r3545 : Chain :=
  ⟨⟨1045704466, 17414258688⟩, 15,
    [⟨⟨619676722, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨403435, 6718464⟩, true, 10, 10⟩,
     ⟨⟨290145844, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r3545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1045704466 17414258688 :=
  path (face J) hinv route9r3545 (by decide +kernel)

/-- Row (2,9), `t = 3702 + 59049z`: buyer `1092005650 + 17414258688z`. -/
def route9r3702 : Chain :=
  ⟨⟨1092005650, 17414258688⟩, 15,
    [⟨⟨970671691, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2246923, 35831808⟩, true, 14, 14⟩,
     ⟨⟨151496596, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨113622292, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨575212852, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r3702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1092005650 17414258688 :=
  path (face J) hinv route9r3702 (by decide +kernel)

/-- Row (2,9), `t = 4095 + 59049z`: buyer `1207906066 + 17414258688z`. -/
def route9r4095 : Chain :=
  ⟨⟨1207906066, 17414258688⟩, 15,
    [⟨⟨335151028, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨47130571, 679477248⟩, false, 23, 23⟩,
     ⟨⟨268423570, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r4095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1207906066 17414258688 :=
  path (face J) hinv route9r4095 (by decide +kernel)

/-- Row (2,9), `t = 4878 + 59049z`: buyer `1438822162 + 17414258688z`. -/
def route9r4878 : Chain :=
  ⟨⟨1438822162, 17414258688⟩, 15,
    [⟨⟨798444082, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨757898155, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨505265419, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨719411122, 8707129344⟩, true, 14, 14⟩,
     ⟨⟨319738258, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r4878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1438822162 17414258688 :=
  path (face J) hinv route9r4878 (by decide +kernel)

/-- Row (2,9), `t = 5029 + 59049z`: buyer `1483353874 + 17414258688z`. -/
def route9r5029 : Chain :=
  ⟨⟨1483353874, 17414258688⟩, 15,
    [⟨⟨1041806836, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨51447250, 603979776⟩, true, 26, 26⟩,
     ⟨⟨18313012, 214990848⟩, true, 15, 15⟩,
     ⟨⟨429211, 5038848⟩, false, 8, 8⟩,
     ⟨⟨390677563, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r5029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1483353874 17414258688 :=
  path (face J) hinv route9r5029 (by decide +kernel)

/-- Row (2,9), `t = 5090 + 59049z`: buyer `1501343506 + 17414258688z`. -/
def route9r5090 : Chain :=
  ⟨⟨1501343506, 17414258688⟩, 15,
    [⟨⟨1054441531, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨395415595, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨833139019, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨416569492, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r5090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1501343506 17414258688 :=
  path (face J) hinv route9r5090 (by decide +kernel)

/-- Row (2,9), `t = 5230 + 59049z`: buyer `1542631186 + 17414258688z`. -/
def route9r5230 : Chain :=
  ⟨⟨1542631186, 17414258688⟩, 15,
    [⟨⟨856050715, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1218869083, 13759414272⟩, true, 21, 21⟩], 15⟩

theorem row9r5230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1542631186 17414258688 :=
  path (face J) hinv route9r5230 (by decide +kernel)

/-- Row (2,9), `t = 5517 + 59049z`: buyer `1627270930 + 17414258688z`. -/
def route9r5517 : Chain :=
  ⟨⟨1627270930, 17414258688⟩, 15,
    [⟨⟨903019762, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨428581675, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1523845972, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨169316146, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨361615762, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r5517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1627270930 17414258688 :=
  path (face J) hinv route9r5517 (by decide +kernel)

/-- Row (2,9), `t = 5567 + 59049z`: buyer `1642016530 + 17414258688z`. -/
def route9r5567 : Chain :=
  ⟨⟨1642016530, 17414258688⟩, 15,
    [⟨⟨1025102836, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨455601268, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨170850484, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1153240498, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨384413563, 4076863488⟩, false, 24, 24⟩], 15⟩

theorem row9r5567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1642016530 17414258688 :=
  path (face J) hinv route9r5567 (by decide +kernel)

/-- Row (2,9), `t = 5669 + 59049z`: buyer `1672097554 + 17414258688z`. -/
def route9r5669 : Chain :=
  ⟨⟨1672097554, 17414258688⟩, 15,
    [⟨⟨330290875, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨24465979, 254803968⟩, true, 20, 20⟩,
     ⟨⟨927895348, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1565823403, 16307453952⟩, true, 26, 26⟩], 15⟩

theorem row9r5669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1672097554 17414258688 :=
  path (face J) hinv route9r5669 (by decide +kernel)

/-- Row (2,9), `t = 5673 + 59049z`: buyer `1673277202 + 17414258688z`. -/
def route9r5673 : Chain :=
  ⟨⟨1673277202, 17414258688⟩, 15,
    [⟨⟨1487357515, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨928549810, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨43525819, 452984832⟩, true, 24, 24⟩,
     ⟨⟨928549972, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r5673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1673277202 17414258688 :=
  path (face J) hinv route9r5673 (by decide +kernel)

/-- Row (2,9), `t = 5683 + 59049z`: buyer `1676226322 + 17414258688z`. -/
def route9r5683 : Chain :=
  ⟨⟨1676226322, 17414258688⟩, 15,
    [⟨⟨882950491, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨930186523, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r5683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1676226322 17414258688 :=
  path (face J) hinv route9r5683 (by decide +kernel)

/-- Row (2,9), `t = 5930 + 59049z`: buyer `1749069586 + 17414258688z`. -/
def route9r5930 : Chain :=
  ⟨⟨1749069586, 17414258688⟩, 15,
    [⟨⟨1381980907, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨307106866, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨5398363, 53747712⟩, true, 13, 13⟩,
     ⟨⟨1091935666, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨242652340, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r5930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1749069586 17414258688 :=
  path (face J) hinv route9r5930 (by decide +kernel)

/-- Row (2,9), `t = 6048 + 59049z`: buyer `1783869202 + 17414258688z`. -/
def route9r6048 : Chain :=
  ⟨⟨1783869202, 17414258688⟩, 15,
    [⟨⟨494960338, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1484881012, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨396415378, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r6048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1783869202 17414258688 :=
  path (face J) hinv route9r6048 (by decide +kernel)

/-- Row (2,9), `t = 6152 + 59049z`: buyer `1814540050 + 17414258688z`. -/
def route9r6152 : Chain :=
  ⟨⟨1814540050, 17414258688⟩, 15,
    [⟨⟨566404210, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1006940818, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1132808212, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨566404084, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨125867602, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r6152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1814540050 17414258688 :=
  path (face J) hinv route9r6152 (by decide +kernel)

/-- Row (2,9), `t = 6659 + 59049z`: buyer `1964060434 + 17414258688z`. -/
def route9r6659 : Chain :=
  ⟨⟨1964060434, 17414258688⟩, 15,
    [⟨⟨1551850219, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨76634578, 679477248⟩, true, 23, 23⟩,
     ⟨⟨544957003, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r6659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1964060434 17414258688 :=
  path (face J) hinv route9r6659 (by decide +kernel)

/-- Row (2,9), `t = 6696 + 59049z`: buyer `1974972178 + 17414258688z`. -/
def route9r6696 : Chain :=
  ⟨⟨1974972178, 17414258688⟩, 15,
    [⟨⟨1849448116, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1232965396, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨547984468, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨82290484, 725594112⟩, true, 12, 12⟩,
     ⟨⟨438882706, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r6696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1974972178 17414258688 :=
  path (face J) hinv route9r6696 (by decide +kernel)

/-- Row (2,9), `t = 6761 + 59049z`: buyer `1994141458 + 17414258688z`. -/
def route9r6761 : Chain :=
  ⟨⟨1994141458, 17414258688⟩, 15,
    [⟨⟨787808971, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1947403, 17006112⟩, false, 5, 5⟩,
     ⟨⟨276651604, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨466849810, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1659910258, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r6761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1994141458 17414258688 :=
  path (face J) hinv route9r6761 (by decide +kernel)

/-- Row (2,9), `t = 6777 + 59049z`: buyer `1998860050 + 17414258688z`. -/
def route9r6777 : Chain :=
  ⟨⟨1998860050, 17414258688⟩, 15,
    [⟨⟨1109225323, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨415959499, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨17331643, 150994944⟩, false, 24, 24⟩,
     ⟨⟨444191122, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r6777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1998860050 17414258688 :=
  path (face J) hinv route9r6777 (by decide +kernel)

/-- Row (2,9), `t = 6947 + 59049z`: buyer `2048995090 + 17414258688z`. -/
def route9r6947 : Chain :=
  ⟨⟨2048995090, 17414258688⟩, 15,
    [⟨⟨1214219314, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨119922859, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨14990356, 127401984⟩, true, 19, 19⟩,
     ⟨⟨1137046708, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r6947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2048995090 17414258688 :=
  path (face J) hinv route9r6947 (by decide +kernel)

/-- Row (2,9), `t = 7151 + 59049z`: buyer `2109157138 + 17414258688z`. -/
def route9r7151 : Chain :=
  ⟨⟨2109157138, 17414258688⟩, 15,
    [⟨⟨740664235, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨292608091, 2415919104⟩, true, 28, 28⟩], 15⟩

theorem row9r7151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2109157138 17414258688 :=
  path (face J) hinv route9r7151 (by decide +kernel)

/-- Row (2,9), `t = 7596 + 59049z`: buyer `2240392978 + 17414258688z`. -/
def route9r7596 : Chain :=
  ⟨⟨2240392978, 17414258688⟩, 15,
    [⟨⟨1243258939, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨24585931, 191102976⟩, true, 18, 18⟩,
     ⟨⟨466222123, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨233111026, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨497865106, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r7596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2240392978 17414258688 :=
  path (face J) hinv route9r7596 (by decide +kernel)

/-- Row (2,9), `t = 7867 + 59049z`: buyer `2320314130 + 17414258688z`. -/
def route9r7867 : Chain :=
  ⟨⟨2320314130, 17414258688⟩, 15,
    [⟨⟨1287609499, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r7867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2320314130 17414258688 :=
  path (face J) hinv route9r7867 (by decide +kernel)

/-- Row (2,9), `t = 8209 + 59049z`: buyer `2421174034 + 17414258688z`. -/
def route9r8209 : Chain :=
  ⟨⟨2421174034, 17414258688⟩, 15,
    [⟨⟨1275350932, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨755763508, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1343579698, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨167947435, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨2015369371, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r8209_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2421174034 17414258688 :=
  path (face J) hinv route9r8209 (by decide +kernel)

/-- Row (2,9), `t = 8321 + 59049z`: buyer `2454204178 + 17414258688z`. -/
def route9r8321 : Chain :=
  ⟨⟨2454204178, 17414258688⟩, 15,
    [⟨⟨646374763, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨170238619, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨242390539, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨680954482, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r8321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2454204178 17414258688 :=
  path (face J) hinv route9r8321 (by decide +kernel)

/-- Row (2,9), `t = 8607 + 59049z`: buyer `2538549010 + 17414258688z`. -/
def route9r8607 : Chain :=
  ⟨⟨2538549010, 17414258688⟩, 15,
    [⟨⟨2256488011, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨352178587, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1408714354, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r8607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2538549010 17414258688 :=
  path (face J) hinv route9r8607 (by decide +kernel)

/-- Row (2,9), `t = 8631 + 59049z`: buyer `2545626898 + 17414258688z`. -/
def route9r8631 : Chain :=
  ⟨⟨2545626898, 17414258688⟩, 15,
    [⟨⟨2118963124, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨353160523, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨88290091, 603979776⟩, false, 26, 26⟩,
     ⟨⟨565694866, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r8631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2545626898 17414258688 :=
  path (face J) hinv route9r8631 (by decide +kernel)

/-- Row (2,9), `t = 9050 + 59049z`: buyer `2669195026 + 17414258688z`. -/
def route9r9050 : Chain :=
  ⟨⟨2669195026, 17414258688⟩, 15,
    [⟨⟨702997867, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1481213611, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r9050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2669195026 17414258688 :=
  path (face J) hinv route9r9050 (by decide +kernel)

/-- Row (2,9), `t = 9323 + 59049z`: buyer `2749706002 + 17414258688z`. -/
def route9r9323 : Chain :=
  ⟨⟨2749706002, 17414258688⟩, 15,
    [⟨⟨1525891483, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r9323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2749706002 17414258688 :=
  path (face J) hinv route9r9323 (by decide +kernel)

/-- Row (2,9), `t = 9369 + 59049z`: buyer `2763271954 + 17414258688z`. -/
def route9r9369 : Chain :=
  ⟨⟨2763271954, 17414258688⟩, 15,
    [⟨⟨766709812, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨35939467, 226492416⟩, true, 23, 23⟩,
     ⟨⟨143758027, 905969664⟩, true, 25, 25⟩,
     ⟨⟨614060434, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r9369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2763271954 17414258688 :=
  path (face J) hinv route9r9369 (by decide +kernel)

/-- Row (2,9), `t = 9414 + 59049z`: buyer `2776542994 + 17414258688z`. -/
def route9r9414 : Chain :=
  ⟨⟨2776542994, 17414258688⟩, 15,
    [⟨⟨1540784107, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨617009554, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r9414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2776542994 17414258688 :=
  path (face J) hinv route9r9414 (by decide +kernel)

/-- Row (2,9), `t = 9777 + 59049z`: buyer `2883596050 + 17414258688z`. -/
def route9r9777 : Chain :=
  ⟨⟨2883596050, 17414258688⟩, 15,
    [⟨⟨2563196491, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨506310418, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨800095474, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r9777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2883596050 17414258688 :=
  path (face J) hinv route9r9777 (by decide +kernel)

/-- Row (2,9), `t = 10051 + 59049z`: buyer `2964401938 + 17414258688z`. -/
def route9r10051 : Chain :=
  ⟨⟨2964401938, 17414258688⟩, 15,
    [⟨⟨1645032475, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r10051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2964401938 17414258688 :=
  path (face J) hinv route9r10051 (by decide +kernel)

/-- Row (2,9), `t = 10097 + 59049z`: buyer `2977967890 + 17414258688z`. -/
def route9r10097 : Chain :=
  ⟨⟨2977967890, 17414258688⟩, 15,
    [⟨⟨826280308, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨19365940, 113246208⟩, false, 22, 22⟩,
     ⟨⟨1176480820, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨464782546, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨522880507, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r10097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2977967890 17414258688 :=
  path (face J) hinv route9r10097 (by decide +kernel)

/-- Row (2,9), `t = 10263 + 59049z`: buyer `3026923282 + 17414258688z`. -/
def route9r10263 : Chain :=
  ⟨⟨3026923282, 17414258688⟩, 15,
    [⟨⟨2690598475, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6228235, 35831808⟩, true, 14, 14⟩,
     ⟨⟨839863666, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1594428724, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r10263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3026923282 17414258688 :=
  path (face J) hinv route9r10263 (by decide +kernel)

/-- Row (2,9), `t = 10973 + 59049z`: buyer `3236310802 + 17414258688z`. -/
def route9r10973 : Chain :=
  ⟨⟨3236310802, 17414258688⟩, 15,
    [⟨⟨1278542539, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨224490322, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨673470964, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1795922578, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1010206450, 5435817984⟩, false, 26, 26⟩], 15⟩

theorem row9r10973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3236310802 17414258688 :=
  path (face J) hinv route9r10973 (by decide +kernel)

/-- Row (2,9), `t = 10992 + 59049z`: buyer `3241914130 + 17414258688z`. -/
def route9r10992 : Chain :=
  ⟨⟨3241914130, 17414258688⟩, 15,
    [⟨⟨2881701451, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨224878987, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1799031979, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨480283570, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨1707674932, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r10992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3241914130 17414258688 :=
  path (face J) hinv route9r10992 (by decide +kernel)

/-- Row (2,9), `t = 11070 + 59049z`: buyer `3264917266 + 17414258688z`. -/
def route9r11070 : Chain :=
  ⟨⟨3264917266, 17414258688⟩, 15,
    [⟨⟨3057407668, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨226474642, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨339711931, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨725537170, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r11070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3264917266 17414258688 :=
  path (face J) hinv route9r11070 (by decide +kernel)

/-- Row (2,9), `t = 11507 + 59049z`: buyer `3393793810 + 17414258688z`. -/
def route9r11507 : Chain :=
  ⟨⟨3393793810, 17414258688⟩, 15,
    [⟨⟨1883314459, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r11507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3393793810 17414258688 :=
  path (face J) hinv route9r11507 (by decide +kernel)

/-- Row (2,9), `t = 11590 + 59049z`: buyer `3418271506 + 17414258688z`. -/
def route9r11590 : Chain :=
  ⟨⟨3418271506, 17414258688⟩, 15,
    [⟨⟨2400761332, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨600190354, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨133375636, 679477248⟩, true, 23, 23⟩,
     ⟨⟨29639026, 150994944⟩, false, 24, 24⟩,
     ⟨⟨900285499, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r11590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3418271506 17414258688 :=
  path (face J) hinv route9r11590 (by decide +kernel)

/-- Row (2,9), `t = 11782 + 59049z`: buyer `3474894610 + 17414258688z`. -/
def route9r11782 : Chain :=
  ⟨⟨3474894610, 17414258688⟩, 15,
    [⟨⟨1928319643, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1372797874, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨915198580, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r11782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3474894610 17414258688 :=
  path (face J) hinv route9r11782 (by decide +kernel)

/-- Row (2,9), `t = 11871 + 59049z`: buyer `3501141778 + 17414258688z`. -/
def route9r11871 : Chain :=
  ⟨⟨3501141778, 17414258688⟩, 15,
    [⟨⟨1942884955, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨778031506, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r11871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3501141778 17414258688 :=
  path (face J) hinv route9r11871 (by decide +kernel)

/-- Row (2,9), `t = 12417 + 59049z`: buyer `3662163730 + 17414258688z`. -/
def route9r12417 : Chain :=
  ⟨⟨3662163730, 17414258688⟩, 15,
    [⟨⟨643013659, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2032240699, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r12417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3662163730 17414258688 :=
  path (face J) hinv route9r12417 (by decide +kernel)

/-- Row (2,9), `t = 12510 + 59049z`: buyer `3689590546 + 17414258688z`. -/
def route9r12510 : Chain :=
  ⟨⟨3689590546, 17414258688⟩, 15,
    [⟨⟨2047460635, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨819909010, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r12510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3689590546 17414258688 :=
  path (face J) hinv route9r12510 (by decide +kernel)

/-- Row (2,9), `t = 12771 + 59049z`: buyer `3766562578 + 17414258688z`. -/
def route9r12771 : Chain :=
  ⟨⟨3766562578, 17414258688⟩, 15,
    [⟨⟨2090174644, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3135261835, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨837013906, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r12771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3766562578 17414258688 :=
  path (face J) hinv route9r12771 (by decide +kernel)

/-- Row (2,9), `t = 12860 + 59049z`: buyer `3792809746 + 17414258688z`. -/
def route9r12860 : Chain :=
  ⟨⟨3792809746, 17414258688⟩, 15,
    [⟨⟨499464658, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1183916242, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2104739956, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r12860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3792809746 17414258688 :=
  path (face J) hinv route9r12860 (by decide +kernel)

/-- Row (2,9), `t = 13048 + 59049z`: buyer `3848253202 + 17414258688z`. -/
def route9r13048 : Chain :=
  ⟨⟨3848253202, 17414258688⟩, 15,
    [⟨⟨2702751220, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨675687826, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1067753611, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1113499, 5038848⟩, false, 8, 8⟩,
     ⟨⟨1013531707, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r13048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3848253202 17414258688 :=
  path (face J) hinv route9r13048 (by decide +kernel)

/-- Row (2,9), `t = 13098 + 59049z`: buyer `3862998802 + 17414258688z`. -/
def route9r13098 : Chain :=
  ⟨⟨3862998802, 17414258688⟩, 15,
    [⟨⟨3433776715, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1071844651, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1356554260, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1205826004, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1071844948, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r13098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3862998802 17414258688 :=
  path (face J) hinv route9r13098 (by decide +kernel)

/-- Row (2,9), `t = 13410 + 59049z`: buyer `3955011346 + 17414258688z`. -/
def route9r13410 : Chain :=
  ⟨⟨3955011346, 17414258688⟩, 15,
    [⟨⟨2194750324, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨823031371, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨878891410, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r13410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3955011346 17414258688 :=
  path (face J) hinv route9r13410 (by decide +kernel)

/-- Row (2,9), `t = 13422 + 59049z`: buyer `3958550290 + 17414258688z`. -/
def route9r13422 : Chain :=
  ⟨⟨3958550290, 17414258688⟩, 15,
    [⟨⟨3518711371, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨8145163, 35831808⟩, true, 14, 14⟩,
     ⟨⟨1098357067, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2085162292, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r13422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3958550290 17414258688 :=
  path (face J) hinv route9r13422 (by decide +kernel)

/-- Row (2,9), `t = 13728 + 59049z`: buyer `4048793362 + 17414258688z`. -/
def route9r13728 : Chain :=
  ⟨⟨4048793362, 17414258688⟩, 15,
    [⟨⟨3598927435, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1263820564, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2246792626, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12496276, 53747712⟩, false, 13, 13⟩,
     ⟨⟨3791462644, 16307453952⟩, false, 26, 26⟩], 15⟩

theorem row9r13728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4048793362 17414258688 :=
  path (face J) hinv route9r13728 (by decide +kernel)

/-- Row (2,9), `t = 13742 + 59049z`: buyer `4052922130 + 17414258688z`. -/
def route9r13742 : Chain :=
  ⟨⟨4052922130, 17414258688⟩, 15,
    [⟨⟨1897664500, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1265109652, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1124541874, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨711624187, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r13742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4052922130 17414258688 :=
  path (face J) hinv route9r13742 (by decide +kernel)

/-- Row (2,9), `t = 13800 + 59049z`: buyer `4070027026 + 17414258688z`. -/
def route9r13800 : Chain :=
  ⟨⟨4070027026, 17414258688⟩, 15,
    [⟨⟨3617801803, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨846965899, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨169584562, 725594112⟩, false, 12, 12⟩,
     ⟨⟨423483220, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1693931860, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨602966962, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨2258575858, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨564643963, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r13800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4070027026 17414258688 :=
  path (face J) hinv route9r13800 (by decide +kernel)

/-- Row (2,9), `t = 14139 + 59049z`: buyer `4170002194 + 17414258688z`. -/
def route9r14139 : Chain :=
  ⟨⟨4170002194, 17414258688⟩, 15,
    [⟨⟨3904967764, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2314055026, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨867770578, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨366090715, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨926667154, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r14139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4170002194 17414258688 :=
  path (face J) hinv route9r14139 (by decide +kernel)

/-- Row (2,9), `t = 14409 + 59049z`: buyer `4249628434 + 17414258688z`. -/
def route9r14409 : Chain :=
  ⟨⟨4249628434, 17414258688⟩, 15,
    [⟨⟨2358241876, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3777447700, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1326510676, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1989766036, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨944361874, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r14409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4249628434 17414258688 :=
  path (face J) hinv route9r14409 (by decide +kernel)

/-- Row (2,9), `t = 14544 + 59049z`: buyer `4289441554 + 17414258688z`. -/
def route9r14544 : Chain :=
  ⟨⟨4289441554, 17414258688⟩, 15,
    [⟨⟨3570502996, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨74385460, 301989888⟩, false, 25, 25⟩,
     ⟨⟨953209234, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r14544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4289441554 17414258688 :=
  path (face J) hinv route9r14544 (by decide +kernel)

/-- Row (2,9), `t = 14760 + 59049z`: buyer `4353142546 + 17414258688z`. -/
def route9r14760 : Chain :=
  ⟨⟨4353142546, 17414258688⟩, 15,
    [⟨⟨1207842427, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3623527252, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨113235220, 452984832⟩, false, 24, 24⟩,
     ⟨⟨967365010, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r14760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4353142546 17414258688 :=
  path (face J) hinv route9r14760 (by decide +kernel)

/-- Row (2,9), `t = 14888 + 59049z`: buyer `4390891282 + 17414258688z`. -/
def route9r14888 : Chain :=
  ⟨⟨4390891282, 17414258688⟩, 15,
    [⟨⟨1370605906, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2436632722, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2741211883, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1827474571, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨913737106, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1541931643, 6115295232⟩, false, 23, 23⟩], 15⟩

theorem row9r14888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4390891282 17414258688 :=
  path (face J) hinv route9r14888 (by decide +kernel)

/-- Row (2,9), `t = 14972 + 59049z`: buyer `4415663890 + 17414258688z`. -/
def route9r14972 : Chain :=
  ⟨⟨4415663890, 17414258688⟩, 15,
    [⟨⟨2325946411, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1225189684, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1837784539, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨459446203, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1837784818, 7247757312⟩, false, 28, 28⟩], 15⟩

theorem row9r14972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4415663890 17414258688 :=
  path (face J) hinv route9r14972 (by decide +kernel)

/-- Row (2,9), `t = 15326 + 59049z`: buyer `4520062738 + 17414258688z`. -/
def route9r15326 : Chain :=
  ⟨⟨4520062738, 17414258688⟩, 15,
    [⟨⟨3571407595, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨529097419, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨595234603, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1254156850, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r15326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4520062738 17414258688 :=
  path (face J) hinv route9r15326 (by decide +kernel)

/-- Row (2,9), `t = 15590 + 59049z`: buyer `4597919506 + 17414258688z`. -/
def route9r15590 : Chain :=
  ⟨⟨4597919506, 17414258688⟩, 15,
    [⟨⟨1816462027, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨44850907, 169869312⟩, false, 21, 21⟩,
     ⟨⟨478410004, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨358807627, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨2551518676, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r15590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4597919506 17414258688 :=
  path (face J) hinv route9r15590 (by decide +kernel)

/-- Row (2,9), `t = 15600 + 59049z`: buyer `4600868626 + 17414258688z`. -/
def route9r15600 : Chain :=
  ⟨⟨4600868626, 17414258688⟩, 15,
    [⟨⟨4089661003, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2553155227, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r15600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4600868626 17414258688 :=
  path (face J) hinv route9r15600 (by decide +kernel)

/-- Row (2,9), `t = 15646 + 59049z`: buyer `4614434578 + 17414258688z`. -/
def route9r15646 : Chain :=
  ⟨⟨4614434578, 17414258688⟩, 15,
    [⟨⟨2430648667, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨160042699, 603979776⟩, false, 26, 26⟩,
     ⟨⟨33759019, 127401984⟩, true, 19, 19⟩,
     ⟨⟨1280341684, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r15646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4614434578 17414258688 :=
  path (face J) hinv route9r15646 (by decide +kernel)

/-- Row (2,9), `t = 15794 + 59049z`: buyer `4658081554 + 17414258688z`. -/
def route9r15794 : Chain :=
  ⟨⟨4658081554, 17414258688⟩, 15,
    [⟨⟨920114875, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1454008690, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2584904338, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r15794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4658081554 17414258688 :=
  path (face J) hinv route9r15794 (by decide +kernel)

/-- Row (2,9), `t = 15929 + 59049z`: buyer `4697894674 + 17414258688z`. -/
def route9r15929 : Chain :=
  ⟨⟨4697894674, 17414258688⟩, 15,
    [⟨⟨2199654388, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1303498891, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨824870395, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r15929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4697894674 17414258688 :=
  path (face J) hinv route9r15929 (by decide +kernel)

/-- Row (2,9), `t = 16055 + 59049z`: buyer `4735053586 + 17414258688z`. -/
def route9r16055 : Chain :=
  ⟨⟨4735053586, 17414258688⟩, 15,
    [⟨⟨3741276907, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1402978834, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨1108526482, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨14614363, 53747712⟩, true, 13, 13⟩,
     ⟨⟨2627618347, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r16055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4735053586 17414258688 :=
  path (face J) hinv route9r16055 (by decide +kernel)

/-- Row (2,9), `t = 16338 + 59049z`: buyer `4818513682 + 17414258688z`. -/
def route9r16338 : Chain :=
  ⟨⟨4818513682, 17414258688⟩, 15,
    [⟨⟨4283123275, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨9914635, 35831808⟩, true, 14, 14⟩,
     ⟨⟨167120884, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1002724786, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2538147124, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r16338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4818513682 17414258688 :=
  path (face J) hinv route9r16338 (by decide +kernel)

/-- Row (2,9), `t = 16340 + 59049z`: buyer `4819103506 + 17414258688z`. -/
def route9r16340 : Chain :=
  ⟨⟨4819103506, 17414258688⟩, 15,
    [⟨⟨1269228907, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4706155, 17006112⟩, false, 5, 5⟩,
     ⟨⟨2005694740, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1692305227, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨2674260082, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r16340_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4819103506 17414258688 :=
  path (face J) hinv route9r16340 (by decide +kernel)

/-- Row (2,9), `t = 16500 + 59049z`: buyer `4866289426 + 17414258688z`. -/
def route9r16500 : Chain :=
  ⟨⟨4866289426, 17414258688⟩, 15,
    [⟨⟨4325590603, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨4050666388, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2700443764, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨84388852, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2700444916, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r16500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4866289426 17414258688 :=
  path (face J) hinv route9r16500 (by decide +kernel)

/-- Row (2,9), `t = 16838 + 59049z`: buyer `4965969682 + 17414258688z`. -/
def route9r16838 : Chain :=
  ⟨⟨4965969682, 17414258688⟩, 15,
    [⟨⟨2066820283, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2755760050, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2755760500, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2066820274, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2615819419, 9172942848⟩, true, 22, 22⟩], 15⟩

theorem row9r16838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4965969682 17414258688 :=
  path (face J) hinv route9r16838 (by decide +kernel)

/-- Row (2,9), `t = 17343 + 59049z`: buyer `5114900242 + 17414258688z`. -/
def route9r17343 : Chain :=
  ⟨⟨5114900242, 17414258688⟩, 15,
    [⟨⟨2838406258, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨142080562, 483729408⟩, false, 13, 13⟩,
     ⟨⟨709601563, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1136644498, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r17343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5114900242 17414258688 :=
  path (face J) hinv route9r17343 (by decide +kernel)

/-- Row (2,9), `t = 17510 + 59049z`: buyer `5164150546 + 17414258688z`. -/
def route9r17510 : Chain :=
  ⟨⟨5164150546, 17414258688⟩, 15,
    [⟨⟨4835930644, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1432868338, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r17510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5164150546 17414258688 :=
  path (face J) hinv route9r17510 (by decide +kernel)

/-- Row (2,9), `t = 17631 + 59049z`: buyer `5199834898 + 17414258688z`. -/
def route9r17631 : Chain :=
  ⟨⟨5199834898, 17414258688⟩, 15,
    [⟨⟨4869346996, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨144439858, 483729408⟩, false, 13, 13⟩,
     ⟨⟨608668372, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨721384660, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1155518866, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r17631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5199834898 17414258688 :=
  path (face J) hinv route9r17631 (by decide +kernel)

/-- Row (2,9), `t = 17774 + 59049z`: buyer `5242007314 + 17414258688z`. -/
def route9r17774 : Chain :=
  ⟨⟨5242007314, 17414258688⟩, 15,
    [⟨⟨3106374706, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨727235380, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2908941652, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r17774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5242007314 17414258688 :=
  path (face J) hinv route9r17774 (by decide +kernel)

/-- Row (2,9), `t = 18090 + 59049z`: buyer `5335199506 + 17414258688z`. -/
def route9r18090 : Chain :=
  ⟨⟨5335199506, 17414258688⟩, 15,
    [⟨⟨4996108180, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨468385138, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1480328308, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1185599890, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r18090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5335199506 17414258688 :=
  path (face J) hinv route9r18090 (by decide +kernel)

/-- Row (2,9), `t = 18675 + 59049z`: buyer `5507723026 + 17414258688z`. -/
def route9r18675 : Chain :=
  ⟨⟨5507723026, 17414258688⟩, 15,
    [⟨⟨1528197499, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2292296212, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨20147131, 63700992⟩, false, 18, 18⟩,
     ⟨⟨1223938450, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r18675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5507723026 17414258688 :=
  path (face J) hinv route9r18675 (by decide +kernel)

/-- Row (2,9), `t = 18969 + 59049z`: buyer `5594427154 + 17414258688z`. -/
def route9r18969 : Chain :=
  ⟨⟨5594427154, 17414258688⟩, 15,
    [⟨⟨3104509627, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1964572498, 6115295232⟩, false, 23, 23⟩], 15⟩

theorem row9r18969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5594427154 17414258688 :=
  path (face J) hinv route9r18969 (by decide +kernel)

/-- Row (2,9), `t = 18981 + 59049z`: buyer `5597966098 + 17414258688z`. -/
def route9r18981 : Chain :=
  ⟨⟨5597966098, 17414258688⟩, 15,
    [⟨⟨3106473490, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4659710347, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨4975970068, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨145615915, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1243992466, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r18981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5597966098 17414258688 :=
  path (face J) hinv route9r18981 (by decide +kernel)

/-- Row (2,9), `t = 19048 + 59049z`: buyer `5617725202 + 17414258688z`. -/
def route9r19048 : Chain :=
  ⟨⟨5617725202, 17414258688⟩, 15,
    [⟨⟨2959130971, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨389679787, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3117438388, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r19048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5617725202 17414258688 :=
  path (face J) hinv route9r19048 (by decide +kernel)

/-- Row (2,9), `t = 19254 + 59049z`: buyer `5678477074 + 17414258688z`. -/
def route9r19254 : Chain :=
  ⟨⟨5678477074, 17414258688⟩, 15,
    [⟨⟨5047535179, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2363363092, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1575575668, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2991131956, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r19254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5678477074 17414258688 :=
  path (face J) hinv route9r19254 (by decide +kernel)

/-- Row (2,9), `t = 19487 + 59049z`: buyer `5747191570 + 17414258688z`. -/
def route9r19487 : Chain :=
  ⟨⟨5747191570, 17414258688⟩, 15,
    [⟨⟨3587943403, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨298995220, 905969664⟩, false, 25, 25⟩,
     ⟨⟨3941812, 11943936⟩, false, 14, 14⟩,
     ⟨⟨1195974964, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨797320756, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r19487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5747191570 17414258688 :=
  path (face J) hinv route9r19487 (by decide +kernel)

/-- Row (2,9), `t = 19670 + 59049z`: buyer `5801160466 + 17414258688z`. -/
def route9r19670 : Chain :=
  ⟨⟨5801160466, 17414258688⟩, 15,
    [⟨⟨4074340411, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1609615963, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r19670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5801160466 17414258688 :=
  path (face J) hinv route9r19670 (by decide +kernel)

/-- Row (2,9), `t = 20150 + 59049z`: buyer `5942718226 + 17414258688z`. -/
def route9r20150 : Chain :=
  ⟨⟨5942718226, 17414258688⟩, 15,
    [⟨⟨782580178, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨3297786427, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r20150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5942718226 17414258688 :=
  path (face J) hinv route9r20150 (by decide +kernel)

/-- Row (2,9), `t = 20422 + 59049z`: buyer `6022934290 + 17414258688z`. -/
def route9r20422 : Chain :=
  ⟨⟨6022934290, 17414258688⟩, 15,
    [⟨⟨2115049627, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨27883954, 80621568⟩, true, 12, 12⟩,
     ⟨⟨1057524850, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨1586287252, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1671150322, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r20422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6022934290 17414258688 :=
  path (face J) hinv route9r20422 (by decide +kernel)

/-- Row (2,9), `t = 20700 + 59049z`: buyer `6104919826 + 17414258688z`. -/
def route9r20700 : Chain :=
  ⟨⟨6104919826, 17414258688⟩, 15,
    [⟨⟨5716907092, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨211737268, 603979776⟩, false, 26, 26⟩,
     ⟨⟨5961835, 17006112⟩, true, 5, 5⟩,
     ⟨⟨1356648850, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r20700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6104919826 17414258688 :=
  path (face J) hinv route9r20700 (by decide +kernel)

/-- Row (2,9), `t = 20955 + 59049z`: buyer `6180122386 + 17414258688z`. -/
def route9r20955 : Chain :=
  ⟨⟨6180122386, 17414258688⟩, 15,
    [⟨⟨5493442123, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨12716299, 35831808⟩, true, 14, 14⟩,
     ⟨⟨107172820, 301989888⟩, true, 25, 25⟩,
     ⟨⟨53586388, 150994944⟩, false, 24, 24⟩,
     ⟨⟨3255373108, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r20955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6180122386 17414258688 :=
  path (face J) hinv route9r20955 (by decide +kernel)

/-- Row (2,9), `t = 21151 + 59049z`: buyer `6237925138 + 17414258688z`. -/
def route9r21151 : Chain :=
  ⟨⟨6237925138, 17414258688⟩, 15,
    [⟨⟨2190547099, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3461605291, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r21151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6237925138 17414258688 :=
  path (face J) hinv route9r21151 (by decide +kernel)

/-- Row (2,9), `t = 21333 + 59049z`: buyer `6291599122 + 17414258688z`. -/
def route9r21333 : Chain :=
  ⟨⟨6291599122, 17414258688⟩, 15,
    [⟨⟨5592532555, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨872847604, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨654635764, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨3491390539, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r21333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6291599122 17414258688 :=
  path (face J) hinv route9r21333 (by decide +kernel)

/-- Row (2,9), `t = 21533 + 59049z`: buyer `6350581522 + 17414258688z`. -/
def route9r21533 : Chain :=
  ⟨⟨6350581522, 17414258688⟩, 15,
    [⟨⟨3345162283, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1321545556, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨557527060, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨881030395, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r21533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6350581522 17414258688 :=
  path (face J) hinv route9r21533 (by decide +kernel)

/-- Row (2,9), `t = 21596 + 59049z`: buyer `6369160978 + 17414258688z`. -/
def route9r21596 : Chain :=
  ⟨⟨6369160978, 17414258688⟩, 15,
    [⟨⟨3534431860, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨497029483, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨1325411947, 3623878656⟩, false, 27, 27⟩], 15⟩

theorem row9r21596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6369160978 17414258688 :=
  path (face J) hinv route9r21596 (by decide +kernel)

/-- Row (2,9), `t = 21699 + 59049z`: buyer `6399536914 + 17414258688z`. -/
def route9r21699 : Chain :=
  ⟨⟨6399536914, 17414258688⟩, 15,
    [⟨⟨3551288347, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1422119314, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r21699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6399536914 17414258688 :=
  path (face J) hinv route9r21699 (by decide +kernel)

/-- Row (2,9), `t = 21745 + 59049z`: buyer `6413102866 + 17414258688z`. -/
def route9r21745 : Chain :=
  ⟨⟨6413102866, 17414258688⟩, 15,
    [⟨⟨1779408244, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨633392884, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨2533571506, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1689047668, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r21745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6413102866 17414258688 :=
  path (face J) hinv route9r21745 (by decide +kernel)

/-- Row (2,9), `t = 21834 + 59049z`: buyer `6439350034 + 17414258688z`. -/
def route9r21834 : Chain :=
  ⟨⟨6439350034, 17414258688⟩, 15,
    [⟨⟨1786690900, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1340018452, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨41875570, 113246208⟩, false, 22, 22⟩,
     ⟨⟨94220020, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1430966674, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r21834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6439350034 17414258688 :=
  path (face J) hinv route9r21834 (by decide +kernel)

/-- Row (2,9), `t = 22242 + 59049z`: buyer `6559674130 + 17414258688z`. -/
def route9r22242 : Chain :=
  ⟨⟨6559674130, 17414258688⟩, 15,
    [⟨⟨5830821451, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2047586068, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨575883604, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1383681268, 3673320192⟩, false, 8, 8⟩,
     ⟨⟨2591476210, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1820076562, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r22242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6559674130 17414258688 :=
  path (face J) hinv route9r22242 (by decide +kernel)

/-- Row (2,9), `t = 22464 + 59049z`: buyer `6625144594 + 17414258688z`. -/
def route9r22464 : Chain :=
  ⟨⟨6625144594, 17414258688⟩, 15,
    [⟨⟨6204067732, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨919121140, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4136044978, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1472254354, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r22464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6625144594 17414258688 :=
  path (face J) hinv route9r22464 (by decide +kernel)

/-- Row (2,9), `t = 22536 + 59049z`: buyer `6646378258 + 17414258688z`. -/
def route9r22536 : Chain :=
  ⟨⟨6646378258, 17414258688⟩, 15,
    [⟨⟨922066939, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2766200788, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨230516731, 603979776⟩, false, 26, 26⟩,
     ⟨⟨5907891700, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2333981899, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1476972946, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r22536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6646378258 17414258688 :=
  path (face J) hinv route9r22536 (by decide +kernel)

/-- Row (2,9), `t = 22621 + 59049z`: buyer `6671445778 + 17414258688z`. -/
def route9r22621 : Chain :=
  ⟨⟨6671445778, 17414258688⟩, 15,
    [⟨⟨462772306, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨585696178, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨3702178450, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨54909019, 143327232⟩, true, 16, 16⟩,
     ⟨⟨6247426132, 16307453952⟩, false, 26, 26⟩], 15⟩

theorem row9r22621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6671445778 17414258688 :=
  path (face J) hinv route9r22621 (by decide +kernel)

/-- Row (2,9), `t = 22880 + 59049z`: buyer `6747827986 + 17414258688z`. -/
def route9r22880 : Chain :=
  ⟨⟨6747827986, 17414258688⟩, 15,
    [⟨⟨2665808587, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3744565147, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r22880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6747827986 17414258688 :=
  path (face J) hinv route9r22880 (by decide +kernel)

/-- Row (2,9), `t = 22896 + 59049z`: buyer `6752546578 + 17414258688z`. -/
def route9r22896 : Chain :=
  ⟨⟨6752546578, 17414258688⟩, 15,
    [⟨⟨3747183634, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨197605387, 509607936⟩, true, 21, 21⟩,
     ⟨⟨936795988, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨29274868, 75497472⟩, false, 23, 23⟩,
     ⟨⟨1500565906, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r22896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6752546578 17414258688 :=
  path (face J) hinv route9r22896 (by decide +kernel)

/-- Row (2,9), `t = 23385 + 59049z`: buyer `6896758546 + 17414258688z`. -/
def route9r23385 : Chain :=
  ⟨⟨6896758546, 17414258688⟩, 15,
    [⟨⟨6130452043, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6735115, 17006112⟩, false, 5, 5⟩,
     ⟨⟨1913605300, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨50456395, 127401984⟩, false, 19, 19⟩,
     ⟨⟨3632860468, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r23385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6896758546 17414258688 :=
  path (face J) hinv route9r23385 (by decide +kernel)

/-- Row (2,9), `t = 23699 + 59049z`: buyer `6989360914 + 17414258688z`. -/
def route9r23699 : Chain :=
  ⟨⟨6989360914, 17414258688⟩, 15,
    [⟨⟨3272567707, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3878598763, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r23699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6989360914 17414258688 :=
  path (face J) hinv route9r23699 (by decide +kernel)

/-- Row (2,9), `t = 23763 + 59049z`: buyer `7008235282 + 17414258688z`. -/
def route9r23763 : Chain :=
  ⟨⟨7008235282, 17414258688⟩, 15,
    [⟨⟨6229542475, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1944536347, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r23763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7008235282 17414258688 :=
  path (face J) hinv route9r23763 (by decide +kernel)

/-- Row (2,9), `t = 23790 + 59049z`: buyer `7016197906 + 17414258688z`. -/
def route9r23790 : Chain :=
  ⟨⟨7016197906, 17414258688⟩, 15,
    [⟨⟨6236620363, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2920118491, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨547522219, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1039436722, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨3893491387, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r23790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7016197906 17414258688 :=
  path (face J) hinv route9r23790 (by decide +kernel)

/-- Row (2,9), `t = 23949 + 59049z`: buyer `7063088914 + 17414258688z`. -/
def route9r23949 : Chain :=
  ⟨⟨7063088914, 17414258688⟩, 15,
    [⟨⟨1959756283, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1177181515, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨1860237451, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨6278301460, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1469817163, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1569575314, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r23949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7063088914 17414258688 :=
  path (face J) hinv route9r23949 (by decide +kernel)

/-- Row (2,9), `t = 24192 + 59049z`: buyer `7134752530 + 17414258688z`. -/
def route9r24192 : Chain :=
  ⟨⟨7134752530, 17414258688⟩, 15,
    [⟨⟨6681286324, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2969460658, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨247455028, 603979776⟩, false, 26, 26⟩,
     ⟨⟨469777906, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1585500562, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r24192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7134752530 17414258688 :=
  path (face J) hinv route9r24192 (by decide +kernel)

/-- Row (2,9), `t = 24336 + 59049z`: buyer `7177219858 + 17414258688z`. -/
def route9r24336 : Chain :=
  ⟨⟨7177219858, 17414258688⟩, 15,
    [⟨⟨3982847131, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1594937746, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r24336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7177219858 17414258688 :=
  path (face J) hinv route9r24336 (by decide +kernel)

/-- Row (2,9), `t = 24531 + 59049z`: buyer `7234727698 + 17414258688z`. -/
def route9r24531 : Chain :=
  ⟨⟨7234727698, 17414258688⟩, 15,
    [⟨⟨501844987, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨602893972, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨3011069908, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4516604884, 10871635968⟩, false, 27, 27⟩], 15⟩

theorem row9r24531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7234727698 17414258688 :=
  path (face J) hinv route9r24531 (by decide +kernel)

/-- Row (2,9), `t = 24712 + 59049z`: buyer `7288106770 + 17414258688z`. -/
def route9r24712 : Chain :=
  ⟨⟨7288106770, 17414258688⟩, 15,
    [⟨⟨5118670324, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1279667602, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨284370580, 679477248⟩, true, 23, 23⟩,
     ⟨⟨1011095371, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1919501371, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r24712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7288106770 17414258688 :=
  path (face J) hinv route9r24712 (by decide +kernel)

/-- Row (2,9), `t = 24741 + 59049z`: buyer `7296659218 + 17414258688z`. -/
def route9r24741 : Chain :=
  ⟨⟨7296659218, 17414258688⟩, 15,
    [⟨⟨3036845620, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2024563924, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1012279060, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨253070452, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1621479826, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r24741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7296659218 17414258688 :=
  path (face J) hinv route9r24741 (by decide +kernel)

/-- Row (2,9), `t = 25147 + 59049z`: buyer `7416393490 + 17414258688z`. -/
def route9r25147 : Chain :=
  ⟨⟨7416393490, 17414258688⟩, 15,
    [⟨⟨4115571508, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨434064187, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨2929933234, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1953288820, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r25147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7416393490 17414258688 :=
  path (face J) hinv route9r25147 (by decide +kernel)

/-- Row (2,9), `t = 25563 + 59049z`: buyer `7539076882 + 17414258688z`. -/
def route9r25563 : Chain :=
  ⟨⟨7539076882, 17414258688⟩, 15,
    [⟨⟨6701401675, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨73540747, 169869312⟩, false, 21, 21⟩,
     ⟨⟨2091826036, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r25563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7539076882 17414258688 :=
  path (face J) hinv route9r25563 (by decide +kernel)

/-- Row (2,9), `t = 25875 + 59049z`: buyer `7631089426 + 17414258688z`. -/
def route9r25875 : Chain :=
  ⟨⟨7631089426, 17414258688⟩, 15,
    [⟨⟨4234712500, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3176034418, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨74438299, 169869312⟩, true, 21, 21⟩,
     ⟨⟨1695797650, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r25875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7631089426 17414258688 :=
  path (face J) hinv route9r25875 (by decide +kernel)

/-- Row (2,9), `t = 26370 + 59049z`: buyer `7777070866 + 17414258688z`. -/
def route9r26370 : Chain :=
  ⟨⟨7777070866, 17414258688⟩, 15,
    [⟨⟨6473582740, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4315721842, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2427593428, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨3072422962, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1728237970, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r26370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7777070866 17414258688 :=
  path (face J) hinv route9r26370 (by decide +kernel)

/-- Row (2,9), `t = 26444 + 59049z`: buyer `7798894354 + 17414258688z`. -/
def route9r26444 : Chain :=
  ⟨⟨7798894354, 17414258688⟩, 15,
    [⟨⟨3081044683, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨135244747, 301989888⟩, true, 25, 25⟩,
     ⟨⟨152150347, 339738624⟩, false, 22, 22⟩,
     ⟨⟨1825804306, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨6491748466, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r26444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7798894354 17414258688 :=
  path (face J) hinv route9r26444 (by decide +kernel)

/-- Row (2,9), `t = 27327 + 59049z`: buyer `8059301650 + 17414258688z`. -/
def route9r27327 : Chain :=
  ⟨⟨8059301650, 17414258688⟩, 15,
    [⟨⟨7163823691, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨209640916, 452984832⟩, true, 24, 24⟩,
     ⟨⟨4472339860, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r27327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8059301650 17414258688 :=
  path (face J) hinv route9r27327 (by decide +kernel)

/-- Row (2,9), `t = 28441 + 59049z`: buyer `8387833618 + 17414258688z`. -/
def route9r28441 : Chain :=
  ⟨⟨8387833618, 17414258688⟩, 15,
    [⟨⟨2945521819, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1163662939, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1472760946, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2209141396, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨4654651762, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r28441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8387833618 17414258688 :=
  path (face J) hinv route9r28441 (by decide +kernel)

/-- Row (2,9), `t = 28965 + 59049z`: buyer `8542367506 + 17414258688z`. -/
def route9r28965 : Chain :=
  ⟨⟨8542367506, 17414258688⟩, 15,
    [⟨⟨7593215563, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨27775819, 56623104⟩, true, 21, 21⟩,
     ⟨⟨4740407092, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r28965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8542367506 17414258688 :=
  path (face J) hinv route9r28965 (by decide +kernel)

/-- Row (2,9), `t = 29066 + 59049z`: buyer `8572153618 + 17414258688z`. -/
def route9r29066 : Chain :=
  ⟨⟨8572153618, 17414258688⟩, 15,
    [⟨⟨4515373099, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4756936114, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨445962763, 905969664⟩, false, 25, 25⟩,
     ⟨⟨2006832475, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨7135404436, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4756936267, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r29066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8572153618 17414258688 :=
  path (face J) hinv route9r29066 (by decide +kernel)

/-- Row (2,9), `t = 29427 + 59049z`: buyer `8678616850 + 17414258688z`. -/
def route9r29427 : Chain :=
  ⟨⟨8678616850, 17414258688⟩, 15,
    [⟨⟨5142884059, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1015878331, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨301000987, 603979776⟩, true, 26, 26⟩,
     ⟨⟨3612011851, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4063513330, 8153726976⟩, false, 25, 25⟩], 15⟩

theorem row9r29427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8678616850 17414258688 :=
  path (face J) hinv route9r29427 (by decide +kernel)

/-- Row (2,9), `t = 29460 + 59049z`: buyer `8688348946 + 17414258688z`. -/
def route9r29460 : Chain :=
  ⟨⟨8688348946, 17414258688⟩, 15,
    [⟨⟨7722976843, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨17877259, 35831808⟩, true, 14, 14⟩,
     ⟨⟨301338523, 603979776⟩, true, 26, 26⟩,
     ⟨⟨4576578868, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r29460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8688348946 17414258688 :=
  path (face J) hinv route9r29460 (by decide +kernel)

/-- Row (2,9), `t = 29616 + 59049z`: buyer `8734355218 + 17414258688z`. -/
def route9r29616 : Chain :=
  ⟨⟨8734355218, 17414258688⟩, 15,
    [⟨⟨5175914203, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨3635209972, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4846946635, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5452814962, 10871635968⟩, false, 27, 27⟩], 15⟩

theorem row9r29616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8734355218 17414258688 :=
  path (face J) hinv route9r29616 (by decide +kernel)

/-- Row (2,9), `t = 29897 + 59049z`: buyer `8817225490 + 17414258688z`. -/
def route9r29897 : Chain :=
  ⟨⟨8817225490, 17414258688⟩, 15,
    [⟨⟨5225022514, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2446466635, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1306255636, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨4892933746, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r29897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8817225490 17414258688 :=
  path (face J) hinv route9r29897 (by decide +kernel)

/-- Row (2,9), `t = 29946 + 59049z`: buyer `8831676178 + 17414258688z`. -/
def route9r29946 : Chain :=
  ⟨⟨8831676178, 17414258688⟩, 15,
    [⟨⟨7850378827, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1308396340, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨2450476180, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨64612171, 127401984⟩, false, 19, 19⟩,
     ⟨⟨4652076340, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r29946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8831676178 17414258688 :=
  path (face J) hinv route9r29946 (by decide +kernel)

/-- Row (2,9), `t = 30079 + 59049z`: buyer `8870899474 + 17414258688z`. -/
def route9r30079 : Chain :=
  ⟨⟨8870899474, 17414258688⟩, 15,
    [⟨⟨4672737172, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4922718994, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r30079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8870899474 17414258688 :=
  path (face J) hinv route9r30079 (by decide +kernel)

/-- Row (2,9), `t = 30226 + 59049z`: buyer `8914251538 + 17414258688z`. -/
def route9r30226 : Chain :=
  ⟨⟨8914251538, 17414258688⟩, 15,
    [⟨⟨4695572827, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1391280850, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2347786459, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2473388155, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r30226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8914251538 17414258688 :=
  path (face J) hinv route9r30226 (by decide +kernel)

/-- Row (2,9), `t = 30704 + 59049z`: buyer `9055219474 + 17414258688z`. -/
def route9r30704 : Chain :=
  ⟨⟨9055219474, 17414258688⟩, 15,
    [⟨⟨5025003499, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r30704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9055219474 17414258688 :=
  path (face J) hinv route9r30704 (by decide +kernel)

/-- Row (2,9), `t = 30753 + 59049z`: buyer `9069670162 + 17414258688z`. -/
def route9r30753 : Chain :=
  ⟨⟨9069670162, 17414258688⟩, 15,
    [⟨⟨8493225652, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨251935282, 483729408⟩, false, 13, 13⟩,
     ⟨⟨1061653204, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨157281940, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2015482258, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r30753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9069670162 17414258688 :=
  path (face J) hinv route9r30753 (by decide +kernel)

/-- Row (2,9), `t = 30785 + 59049z`: buyer `9079107346 + 17414258688z`. -/
def route9r30785 : Chain :=
  ⟨⟨9079107346, 17414258688⟩, 15,
    [⟨⟨1594136818, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1889347339, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1062757810, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨2834021035, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨5038259572, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r30785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9079107346 17414258688 :=
  path (face J) hinv route9r30785 (by decide +kernel)

/-- Row (2,9), `t = 30888 + 59049z`: buyer `9109483282 + 17414258688z`. -/
def route9r30888 : Chain :=
  ⟨⟨9109483282, 17414258688⟩, 15,
    [⟨⟨5055116059, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2024329618, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r30888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9109483282 17414258688 :=
  path (face J) hinv route9r30888 (by decide +kernel)

/-- Row (2,9), `t = 30978 + 59049z`: buyer `9136025362 + 17414258688z`. -/
def route9r30978 : Chain :=
  ⟨⟨9136025362, 17414258688⟩, 15,
    [⟨⟨2534922514, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨712946962, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨5287051, 10077696⟩, false, 9, 9⟩,
     ⟨⟨2138840596, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2030227858, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r30978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9136025362 17414258688 :=
  path (face J) hinv route9r30978 (by decide +kernel)

/-- Row (2,9), `t = 31273 + 59049z`: buyer `9223024402 + 17414258688z`. -/
def route9r31273 : Chain :=
  ⟨⟨9223024402, 17414258688⟩, 15,
    [⟨⟨6477624820, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨319882708, 603979776⟩, true, 26, 26⟩,
     ⟨⟨39985300, 75497472⟩, false, 23, 23⟩,
     ⟨⟨179933995, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2429109307, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r31273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9223024402 17414258688 :=
  path (face J) hinv route9r31273 (by decide +kernel)

/-- Row (2,9), `t = 31496 + 59049z`: buyer `9288789778 + 17414258688z`. -/
def route9r31496 : Chain :=
  ⟨⟨9288789778, 17414258688⟩, 15,
    [⟨⟨4892860459, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨161081803, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1087302322, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨2577309211, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r31496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9288789778 17414258688 :=
  path (face J) hinv route9r31496 (by decide +kernel)

/-- Row (2,9), `t = 31707 + 59049z`: buyer `9351016210 + 17414258688z`. -/
def route9r31707 : Chain :=
  ⟨⟨9351016210, 17414258688⟩, 15,
    [⟨⟨5189149675, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2078003602, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r31707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9351016210 17414258688 :=
  path (face J) hinv route9r31707 (by decide +kernel)

/-- Row (2,9), `t = 31811 + 59049z`: buyer `9381687058 + 17414258688z`. -/
def route9r31811 : Chain :=
  ⟨⟨9381687058, 17414258688⟩, 15,
    [⟨⟨5856941044, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2603084914, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6589058482, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2196352891, 4076863488⟩, false, 24, 24⟩], 15⟩

theorem row9r31811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9381687058 17414258688 :=
  path (face J) hinv route9r31811 (by decide +kernel)

/-- Row (2,9), `t = 32499 + 59049z`: buyer `9584586514 + 17414258688z`. -/
def route9r32499 : Chain :=
  ⟨⟨9584586514, 17414258688⟩, 15,
    [⟨⟨2659382299, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2129908114, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r32499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9584586514 17414258688 :=
  path (face J) hinv route9r32499 (by decide +kernel)

/-- Row (2,9), `t = 32731 + 59049z`: buyer `9653006098 + 17414258688z`. -/
def route9r32731 : Chain :=
  ⟨⟨9653006098, 17414258688⟩, 15,
    [⟨⟨6779614708, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨635588875, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨5356732564, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨52965739, 95551488⟩, false, 17, 17⟩,
     ⟨⟨2542355515, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r32731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9653006098 17414258688 :=
  path (face J) hinv route9r32731 (by decide +kernel)

/-- Row (2,9), `t = 32797 + 59049z`: buyer `9672470290 + 17414258688z`. -/
def route9r32797 : Chain :=
  ⟨⟨9672470290, 17414258688⟩, 15,
    [⟨⟨5367533851, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r32797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9672470290 17414258688 :=
  path (face J) hinv route9r32797 (by decide +kernel)

/-- Row (2,9), `t = 32940 + 59049z`: buyer `9714642706 + 17414258688z`. -/
def route9r32940 : Chain :=
  ⟨⟨9714642706, 17414258688⟩, 15,
    [⟨⟨9097205428, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1279294507, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1010800594, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1347733963, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2158809490, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r32940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9714642706 17414258688 :=
  path (face J) hinv route9r32940 (by decide +kernel)

/-- Row (2,9), `t = 33044 + 59049z`: buyer `9745313554 + 17414258688z`. -/
def route9r33044 : Chain :=
  ⟨⟨9745313554, 17414258688⟩, 15,
    [⟨⟨6083951275, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨63374491, 113246208⟩, true, 22, 22⟩,
     ⟨⟨2703978388, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨253497979, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1351989172, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r33044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9745313554 17414258688 :=
  path (face J) hinv route9r33044 (by decide +kernel)

/-- Row (2,9), `t = 33161 + 59049z`: buyer `9779818258 + 17414258688z`. -/
def route9r33161 : Chain :=
  ⟨⟨9779818258, 17414258688⟩, 15,
    [⟨⟨5427104347, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r33161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9779818258 17414258688 :=
  path (face J) hinv route9r33161 (by decide +kernel)

/-- Row (2,9), `t = 33229 + 59049z`: buyer `9799872274 + 17414258688z`. -/
def route9r33229 : Chain :=
  ⟨⟨9799872274, 17414258688⟩, 15,
    [⟨⟨1359558226, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4078674676, 7247757312⟩, false, 28, 28⟩], 15⟩

theorem row9r33229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9799872274 17414258688 :=
  path (face J) hinv route9r33229 (by decide +kernel)

/-- Row (2,9), `t = 33348 + 59049z`: buyer `9834966802 + 17414258688z`. -/
def route9r33348 : Chain :=
  ⟨⟨9834966802, 17414258688⟩, 15,
    [⟨⟨8742192715, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨575617627, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨682213483, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨5180558644, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r33348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9834966802 17414258688 :=
  path (face J) hinv route9r33348 (by decide +kernel)

/-- Row (2,9), `t = 33425 + 59049z`: buyer `9857675026 + 17414258688z`. -/
def route9r33425 : Chain :=
  ⟨⟨9857675026, 17414258688⟩, 15,
    [⟨⟨4615573492, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3077048980, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1538524468, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1367577307, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1730840059, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r33425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9857675026 17414258688 :=
  path (face J) hinv route9r33425 (by decide +kernel)

/-- Row (2,9), `t = 33616 + 59049z`: buyer `9914003218 + 17414258688z`. -/
def route9r33616 : Chain :=
  ⟨⟨9914003218, 17414258688⟩, 15,
    [⟨⟨5501567467, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r33616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9914003218 17414258688 :=
  path (face J) hinv route9r33616 (by decide +kernel)

/-- Row (2,9), `t = 33801 + 59049z`: buyer `9968561938 + 17414258688z`. -/
def route9r33801 : Chain :=
  ⟨⟨9968561938, 17414258688⟩, 15,
    [⟨⟨5907295963, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1166873275, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨8297765524, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2765921842, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4667493106, 8153726976⟩, false, 25, 25⟩], 15⟩

theorem row9r33801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9968561938 17414258688 :=
  path (face J) hinv route9r33801 (by decide +kernel)

/-- Row (2,9), `t = 34299 + 59049z`: buyer `10115428114 + 17414258688z`. -/
def route9r34299 : Chain :=
  ⟨⟨10115428114, 17414258688⟩, 15,
    [⟨⟨2806671988, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4210007986, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1052501995, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨2247872914, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r34299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10115428114 17414258688 :=
  path (face J) hinv route9r34299 (by decide +kernel)

/-- Row (2,9), `t = 34617 + 59049z`: buyer `10209210130 + 17414258688z`. -/
def route9r34617 : Chain :=
  ⟨⟨10209210130, 17414258688⟩, 15,
    [⟨⟨5665386331, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r34617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10209210130 17414258688 :=
  path (face J) hinv route9r34617 (by decide +kernel)

/-- Row (2,9), `t = 34655 + 59049z`: buyer `10220416786 + 17414258688z`. -/
def route9r34655 : Chain :=
  ⟨⟨10220416786, 17414258688⟩, 15,
    [⟨⟨5383594027, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2835802612, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨4253703922, 7247757312⟩, false, 28, 28⟩], 15⟩

theorem row9r34655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10220416786 17414258688 :=
  path (face J) hinv route9r34655 (by decide +kernel)

/-- Row (2,9), `t = 34979 + 59049z`: buyer `10315968274 + 17414258688z`. -/
def route9r34979 : Chain :=
  ⟨⟨10315968274, 17414258688⟩, 15,
    [⟨⟨7245234235, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨50314123, 84934656⟩, false, 20, 20⟩,
     ⟨⟨5433925780, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨5724629515, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r34979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10315968274 17414258688 :=
  path (face J) hinv route9r34979 (by decide +kernel)

/-- Row (2,9), `t = 35090 + 59049z`: buyer `10348703506 + 17414258688z`. -/
def route9r35090 : Chain :=
  ⟨⟨10348703506, 17414258688⟩, 15,
    [⟨⟨8176753387, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1817056306, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨31940443, 53747712⟩, true, 13, 13⟩,
     ⟨⟨1435698811, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r35090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10348703506 17414258688 :=
  path (face J) hinv route9r35090 (by decide +kernel)

/-- Row (2,9), `t = 35176 + 59049z`: buyer `10374065938 + 17414258688z`. -/
def route9r35176 : Chain :=
  ⟨⟨10374065938, 17414258688⟩, 15,
    [⟨⟨719608699, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4317652180, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6476478292, 10871635968⟩, false, 27, 27⟩], 15⟩

theorem row9r35176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10374065938 17414258688 :=
  path (face J) hinv route9r35176 (by decide +kernel)

/-- Row (2,9), `t = 35535 + 59049z`: buyer `10479939346 + 17414258688z`. -/
def route9r35535 : Chain :=
  ⟨⟨10479939346, 17414258688⟩, 15,
    [⟨⟨9315501643, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨181738162, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1453905451, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5520297268, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r35535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10479939346 17414258688 :=
  path (face J) hinv route9r35535 (by decide +kernel)

/-- Row (2,9), `t = 35974 + 59049z`: buyer `10609405714 + 17414258688z`. -/
def route9r35974 : Chain :=
  ⟨⟨10609405714, 17414258688⟩, 15,
    [⟨⟨5887466452, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2794246804, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨6623399755, 10871635968⟩, false, 27, 27⟩], 15⟩

theorem row9r35974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10609405714 17414258688 :=
  path (face J) hinv route9r35974 (by decide +kernel)

/-- Row (2,9), `t = 36021 + 59049z`: buyer `10623266578 + 17414258688z`. -/
def route9r36021 : Chain :=
  ⟨⟨10623266578, 17414258688⟩, 15,
    [⟨⟨9442903627, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨21858571, 35831808⟩, true, 14, 14⟩,
     ⟨⟨5895158194, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5595794740, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r36021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10623266578 17414258688 :=
  path (face J) hinv route9r36021 (by decide +kernel)

/-- Row (2,9), `t = 36063 + 59049z`: buyer `10635652882 + 17414258688z`. -/
def route9r36063 : Chain :=
  ⟨⟨10635652882, 17414258688⟩, 15,
    [⟨⟨5902031764, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨368876980, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2363478418, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r36063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10635652882 17414258688 :=
  path (face J) hinv route9r36063 (by decide +kernel)

/-- Row (2,9), `t = 36074 + 59049z`: buyer `10638896914 + 17414258688z`. -/
def route9r36074 : Chain :=
  ⟨⟨10638896914, 17414258688⟩, 15,
    [⟨⟨2802014002, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2951915995, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨8855747956, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r36074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10638896914 17414258688 :=
  path (face J) hinv route9r36074 (by decide +kernel)

/-- Row (2,9), `t = 36702 + 59049z`: buyer `10824101650 + 17414258688z`. -/
def route9r36702 : Chain :=
  ⟨⟨10824101650, 17414258688⟩, 15,
    [⟨⟨6006607444, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1689358258, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨2405355922, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r36702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10824101650 17414258688 :=
  path (face J) hinv route9r36702 (by decide +kernel)

/-- Row (2,9), `t = 36890 + 59049z`: buyer `10879545106 + 17414258688z`. -/
def route9r36890 : Chain :=
  ⟨⟨10879545106, 17414258688⟩, 15,
    [⟨⟨6447137842, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1611784459, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨849005803, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨6037374619, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r36890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10879545106 17414258688 :=
  path (face J) hinv route9r36890 (by decide +kernel)

/-- Row (2,9), `t = 37049 + 59049z`: buyer `10926436114 + 17414258688z`. -/
def route9r37049 : Chain :=
  ⟨⟨10926436114, 17414258688⟩, 15,
    [⟨⟨6821320276, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨22482379, 35831808⟩, false, 14, 14⟩,
     ⟨⟨3836992555, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨10231980148, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3031697899, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r37049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10926436114 17414258688 :=
  path (face J) hinv route9r37049 (by decide +kernel)

/-- Row (2,9), `t = 37314 + 59049z`: buyer `11004587794 + 17414258688z`. -/
def route9r37314 : Chain :=
  ⟨⟨11004587794, 17414258688⟩, 15,
    [⟨⟨10305164980, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨305682994, 483729408⟩, false, 13, 13⟩,
     ⟨⟨1288145620, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨23854546, 37748736⟩, false, 22, 22⟩,
     ⟨⟨2445463954, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r37314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11004587794 17414258688 :=
  path (face J) hinv route9r37314 (by decide +kernel)

/-- Row (2,9), `t = 37701 + 59049z`: buyer `11118718738 + 17414258688z`. -/
def route9r37701 : Chain :=
  ⟨⟨11118718738, 17414258688⟩, 15,
    [⟨⟨6170098996, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨96407794, 150994944⟩, false, 24, 24⟩,
     ⟨⟨3085049458, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨5856773554, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2470826386, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r37701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11118718738 17414258688 :=
  path (face J) hinv route9r37701 (by decide +kernel)

/-- Row (2,9), `t = 37773 + 59049z`: buyer `11139952402 + 17414258688z`. -/
def route9r37773 : Chain :=
  ⟨⟨11139952402, 17414258688⟩, 15,
    [⟨⟨10431926164, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨977993074, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨217331794, 339738624⟩, true, 22, 22⟩,
     ⟨⟨772735195, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2475544978, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r37773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11139952402 17414258688 :=
  path (face J) hinv route9r37773 (by decide +kernel)

/-- Row (2,9), `t = 37814 + 59049z`: buyer `11152043794 + 17414258688z`. -/
def route9r37814 : Chain :=
  ⟨⟨11152043794, 17414258688⟩, 15,
    [⟨⟨5874327595, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨217567666, 339738624⟩, true, 22, 22⟩,
     ⟨⟨1547148178, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨367145515, 573308928⟩, true, 18, 18⟩,
     ⟨⟨773574004, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r37814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11152043794 17414258688 :=
  path (face J) hinv route9r37814 (by decide +kernel)

/-- Row (2,9), `t = 38505 + 59049z`: buyer `11355827986 + 17414258688z`. -/
def route9r38505 : Chain :=
  ⟨⟨11355827986, 17414258688⟩, 15,
    [⟨⟨2658520315, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3150838891, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r38505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11355827986 17414258688 :=
  path (face J) hinv route9r38505 (by decide +kernel)

/-- Row (2,9), `t = 39292 + 59049z`: buyer `11587923730 + 17414258688z`. -/
def route9r39292 : Chain :=
  ⟨⟨11587923730, 17414258688⟩, 15,
    [⟨⟨8138569204, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6866917876, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3215237266, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3352987, 5038848⟩, false, 8, 8⟩,
     ⟨⟨3051963451, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r39292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11587923730 17414258688 :=
  path (face J) hinv route9r39292 (by decide +kernel)

/-- Row (2,9), `t = 39792 + 59049z`: buyer `11735379730 + 17414258688z`. -/
def route9r39792 : Chain :=
  ⟨⟨11735379730, 17414258688⟩, 15,
    [⟨⟨10431448651, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨3663169714, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨610528276, 905969664⟩, true, 25, 25⟩,
     ⟨⟨6512302036, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r39792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11735379730 17414258688 :=
  path (face J) hinv route9r39792 (by decide +kernel)

/-- Row (2,9), `t = 40256 + 59049z`: buyer `11872218898 + 17414258688z`. -/
def route9r40256 : Chain :=
  ⟨⟨11872218898, 17414258688⟩, 15,
    [⟨⟨2345129659, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨3294118900, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨329783860, 483729408⟩, false, 13, 13⟩,
     ⟨⟨3294119035, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3294119026, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r40256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11872218898 17414258688 :=
  path (face J) hinv route9r40256 (by decide +kernel)

/-- Row (2,9), `t = 40530 + 59049z`: buyer `11953024786 + 17414258688z`. -/
def route9r40530 : Chain :=
  ⟨⟨11953024786, 17414258688⟩, 15,
    [⟨⟨10624910923, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6633079579, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r40530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11953024786 17414258688 :=
  path (face J) hinv route9r40530 (by decide +kernel)

/-- Row (2,9), `t = 40724 + 59049z`: buyer `12010237714 + 17414258688z`. -/
def route9r40724 : Chain :=
  ⟨⟨12010237714, 17414258688⟩, 15,
    [⟨⟨7117177906, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6664828690, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r40724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12010237714 17414258688 :=
  path (face J) hinv route9r40724 (by decide +kernel)

/-- Row (2,9), `t = 40985 + 59049z`: buyer `12087209746 + 17414258688z`. -/
def route9r40985 : Chain :=
  ⟨⟨12087209746, 17414258688⟩, 15,
    [⟨⟨2387596987, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨6707542699, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r40985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12087209746 17414258688 :=
  path (face J) hinv route9r40985 (by decide +kernel)

/-- Row (2,9), `t = 41066 + 59049z`: buyer `12111097618 + 17414258688z`. -/
def route9r41066 : Chain :=
  ⟨⟨12111097618, 17414258688⟩, 15,
    [⟨⟨2392315579, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨210024946, 301989888⟩, true, 25, 25⟩,
     ⟨⟨66453211, 95551488⟩, true, 17, 17⟩,
     ⟨⟨6720798772, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r41066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12111097618 17414258688 :=
  path (face J) hinv route9r41066 (by decide +kernel)

/-- Row (2,9), `t = 41274 + 59049z`: buyer `12172439314 + 17414258688z`. -/
def route9r41274 : Chain :=
  ⟨⟨12172439314, 17414258688⟩, 15,
    [⟨⟨6754839058, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7599194011, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨5066129323, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨6086219698, 8707129344⟩, true, 14, 14⟩,
     ⟨⟨2704986514, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r41274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12172439314 17414258688 :=
  path (face J) hinv route9r41274 (by decide +kernel)

/-- Row (2,9), `t = 41430 + 59049z`: buyer `12218445586 + 17414258688z`. -/
def route9r41430 : Chain :=
  ⟨⟨12218445586, 17414258688⟩, 15,
    [⟨⟨10860840523, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨10170552916, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3142603, 4478976⟩, true, 11, 11⟩,
     ⟨⟨6780369268, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r41430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12218445586 17414258688 :=
  path (face J) hinv route9r41430 (by decide +kernel)

/-- Row (2,9), `t = 42273 + 59049z`: buyer `12467056402 + 17414258688z`. -/
def route9r42273 : Chain :=
  ⟨⟨12467056402, 17414258688⟩, 15,
    [⟨⟨6918330610, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨346307122, 483729408⟩, false, 13, 13⟩,
     ⟨⟨4925256850, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2770456978, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r42273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12467056402 17414258688 :=
  path (face J) hinv route9r42273 (by decide +kernel)

/-- Row (2,9), `t = 42623 + 59049z`: buyer `12570275602 + 17414258688z`. -/
def route9r42623 : Chain :=
  ⟨⟨12570275602, 17414258688⟩, 15,
    [⟨⟨9932069611, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨5231707444, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6975609931, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r42623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12570275602 17414258688 :=
  path (face J) hinv route9r42623 (by decide +kernel)

/-- Row (2,9), `t = 43353 + 59049z`: buyer `12785561362 + 17414258688z`. -/
def route9r43353 : Chain :=
  ⟨⟨12785561362, 17414258688⟩, 15,
    [⟨⟨7095078235, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2841235858, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r43353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12785561362 17414258688 :=
  path (face J) hinv route9r43353 (by decide +kernel)

/-- Row (2,9), `t = 43532 + 59049z`: buyer `12838350610 + 17414258688z`. -/
def route9r43532 : Chain :=
  ⟨⟨12838350610, 17414258688⟩, 15,
    [⟨⟨7607911474, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨140887243, 191102976⟩, true, 18, 18⟩,
     ⟨⟨1901977876, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨3562186258, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r43532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12838350610 17414258688 :=
  path (face J) hinv route9r43532 (by decide +kernel)

/-- Row (2,9), `t = 43577 + 59049z`: buyer `12851621650 + 17414258688z`. -/
def route9r43577 : Chain :=
  ⟨⟨12851621650, 17414258688⟩, 15,
    [⟨⟨2538591931, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1337200660, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨3565868500, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r43577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12851621650 17414258688 :=
  path (face J) hinv route9r43577 (by decide +kernel)

/-- Row (2,9), `t = 43689 + 59049z`: buyer `12884651794 + 17414258688z`. -/
def route9r43689 : Chain :=
  ⟨⟨12884651794, 17414258688⟩, 15,
    [⟨⟨8043824683, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2147441995, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨2545116436, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1787516596, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r43689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12884651794 17414258688 :=
  path (face J) hinv route9r43689 (by decide +kernel)

/-- Row (2,9), `t = 43807 + 59049z`: buyer `12919451410 + 17414258688z`. -/
def route9r43807 : Chain :=
  ⟨⟨12919451410, 17414258688⟩, 15,
    [⟨⟨3584688850, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨10754066548, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r43807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12919451410 17414258688 :=
  path (face J) hinv route9r43807 (by decide +kernel)

/-- Row (2,9), `t = 43875 + 59049z`: buyer `12939505426 + 17414258688z`. -/
def route9r43875 : Chain :=
  ⟨⟨12939505426, 17414258688⟩, 15,
    [⟨⟨12117104308, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5385379762, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨28048843, 37748736⟩, true, 22, 22⟩,
     ⟨⟨504879346, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2875445650, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r43875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12939505426 17414258688 :=
  path (face J) hinv route9r43875 (by decide +kernel)

/-- Row (2,9), `t = 44253 + 59049z`: buyer `13050982162 + 17414258688z`. -/
def route9r44253 : Chain :=
  ⟨⟨13050982162, 17414258688⟩, 15,
    [⟨⟨7242367924, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8147663794, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2900218258, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r44253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13050982162 17414258688 :=
  path (face J) hinv route9r44253 (by decide +kernel)

/-- Row (2,9), `t = 44261 + 59049z`: buyer `13053341458 + 17414258688z`. -/
def route9r44261 : Chain :=
  ⟨⟨13053341458, 17414258688⟩, 15,
    [⟨⟨7243677163, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r44261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13053341458 17414258688 :=
  path (face J) hinv route9r44261 (by decide +kernel)

/-- Row (2,9), `t = 44334 + 59049z`: buyer `13074870034 + 17414258688z`. -/
def route9r44334 : Chain :=
  ⟨⟨13074870034, 17414258688⟩, 15,
    [⟨⟨12243865492, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7255623988, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1020322036, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨80709067, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2905526674, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r44334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13074870034 17414258688 :=
  path (face J) hinv route9r44334 (by decide +kernel)

/-- Row (2,9), `t = 44364 + 59049z`: buyer `13083717394 + 17414258688z`. -/
def route9r44364 : Chain :=
  ⟨⟨13083717394, 17414258688⟩, 15,
    [⟨⟨11629971019, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨907566706, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨430739668, 573308928⟩, false, 18, 18⟩,
     ⟨⟨7260533650, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r44364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13083717394 17414258688 :=
  path (face J) hinv route9r44364 (by decide +kernel)

/-- Row (2,9), `t = 44395 + 59049z`: buyer `13092859666 + 17414258688z`. -/
def route9r44395 : Chain :=
  ⟨⟨13092859666, 17414258688⟩, 15,
    [⟨⟨9195533812, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨7265606932, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨908200882, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨3788443, 5038848⟩, false, 8, 8⟩,
     ⟨⟨3448325179, 4586471424⟩, false, 21, 21⟩], 15⟩

theorem row9r44395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13092859666 17414258688 :=
  path (face J) hinv route9r44395 (by decide +kernel)

/-- Row (2,9), `t = 45626 + 59049z`: buyer `13455896338 + 17414258688z`. -/
def route9r45626 : Chain :=
  ⟨⟨13455896338, 17414258688⟩, 15,
    [⟨⟨7467066523, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r45626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13455896338 17414258688 :=
  path (face J) hinv route9r45626 (by decide +kernel)

/-- Row (2,9), `t = 45638 + 59049z`: buyer `13459435282 + 17414258688z`. -/
def route9r45638 : Chain :=
  ⟨⟨13459435282, 17414258688⟩, 15,
    [⟨⟨7975961650, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨13143979, 17006112⟩, false, 5, 5⟩,
     ⟨⟨3150997012, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1993990420, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨7469030386, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r45638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13459435282 17414258688 :=
  path (face J) hinv route9r45638 (by decide +kernel)

/-- Row (2,9), `t = 46062 + 59049z`: buyer `13584477970 + 17414258688z`. -/
def route9r46062 : Chain :=
  ⟨⟨13584477970, 17414258688⟩, 15,
    [⟨⟨12721084084, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨8480722708, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨471151252, 603979776⟩, false, 26, 26⟩,
     ⟨⟨3018772882, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r46062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13584477970 17414258688 :=
  path (face J) hinv route9r46062 (by decide +kernel)

/-- Row (2,9), `t = 46127 + 59049z`: buyer `13603647250 + 17414258688z`. -/
def route9r46127 : Chain :=
  ⟨⟨13603647250, 17414258688⟩, 15,
    [⟨⟨5374280395, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨58977010, 75497472⟩, true, 23, 23⟩,
     ⟨⟨3184758802, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨11323586674, 14495514624⟩, false, 29, 29⟩], 15⟩

theorem row9r46127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13603647250 17414258688 :=
  path (face J) hinv route9r46127 (by decide +kernel)

/-- Row (2,9), `t = 46166 + 59049z`: buyer `13615148818 + 17414258688z`. -/
def route9r46166 : Chain :=
  ⟨⟨13615148818, 17414258688⟩, 15,
    [⟨⟨8499870379, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨126066187, 161243136⟩, false, 13, 13⟩,
     ⟨⟨44270155, 56623104⟩, true, 21, 21⟩,
     ⟨⟨1062483796, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨7555440331, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r46166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13615148818 17414258688 :=
  path (face J) hinv route9r46166 (by decide +kernel)

/-- Row (2,9), `t = 46526 + 59049z`: buyer `13721317138 + 17414258688z`. -/
def route9r46526 : Chain :=
  ⟨⟨13721317138, 17414258688⟩, 15,
    [⟨⟨7614356212, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨267692203, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2855383579, 3623878656⟩, false, 27, 27⟩], 15⟩

theorem row9r46526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13721317138 17414258688 :=
  path (face J) hinv route9r46526 (by decide +kernel)

/-- Row (2,9), `t = 46805 + 59049z`: buyer `13803597586 + 17414258688z`. -/
def route9r46805 : Chain :=
  ⟨⟨13803597586, 17414258688⟩, 15,
    [⟨⟨7271030827, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨359063218, 452984832⟩, true, 24, 24⟩,
     ⟨⟨7660016011, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r46805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13803597586 17414258688 :=
  path (face J) hinv route9r46805 (by decide +kernel)

/-- Row (2,9), `t = 46853 + 59049z`: buyer `13817753362 + 17414258688z`. -/
def route9r46853 : Chain :=
  ⟨⟨13817753362, 17414258688⟩, 15,
    [⟨⟨8188298290, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2047074571, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨454905460, 573308928⟩, true, 18, 18⟩,
     ⟨⟨3833935732, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r46853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13817753362 17414258688 :=
  path (face J) hinv route9r46853 (by decide +kernel)

/-- Row (2,9), `t = 46890 + 59049z`: buyer `13828665106 + 17414258688z`. -/
def route9r46890 : Chain :=
  ⟨⟨13828665106, 17414258688⟩, 15,
    [⟨⟨7673926708, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨134893243, 169869312⟩, false, 21, 21⟩,
     ⟨⟨384129586, 483729408⟩, false, 13, 13⟩,
     ⟨⟨5463176338, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3073036690, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r46890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13828665106 17414258688 :=
  path (face J) hinv route9r46890 (by decide +kernel)

/-- Row (2,9), `t = 46979 + 59049z`: buyer `13854912274 + 17414258688z`. -/
def route9r46979 : Chain :=
  ⟨⟨13854912274, 17414258688⟩, 15,
    [⟨⟨2736772795, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1922122891, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨384858676, 483729408⟩, false, 13, 13⟩,
     ⟨⟨1216343467, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨7688492020, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r46979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13854912274 17414258688 :=
  path (face J) hinv route9r46979 (by decide +kernel)

/-- Row (2,9), `t = 47082 + 59049z`: buyer `13885288210 + 17414258688z`. -/
def route9r47082 : Chain :=
  ⟨⟨13885288210, 17414258688⟩, 15,
    [⟨⟨7705348507, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r47082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13885288210 17414258688 :=
  path (face J) hinv route9r47082 (by decide +kernel)

/-- Row (2,9), `t = 47685 + 59049z`: buyer `14063120146 + 17414258688z`. -/
def route9r47685 : Chain :=
  ⟨⟨14063120146, 17414258688⟩, 15,
    [⟨⟨12500551243, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6584651956, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨121937995, 150994944⟩, true, 24, 24⟩,
     ⟨⟨3902016340, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7407734068, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r47685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14063120146 17414258688 :=
  path (face J) hinv route9r47685 (by decide +kernel)

/-- Row (2,9), `t = 47810 + 59049z`: buyer `14099984146 + 17414258688z`. -/
def route9r47810 : Chain :=
  ⟨⟨14099984146, 17414258688⟩, 15,
    [⟨⟨7824489499, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r47810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14099984146 17414258688 :=
  path (face J) hinv route9r47810 (by decide +kernel)

/-- Row (2,9), `t = 47997 + 59049z`: buyer `14155132690 + 17414258688z`. -/
def route9r47997 : Chain :=
  ⟨⟨14155132690, 17414258688⟩, 15,
    [⟨⟨11782639540, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3927546514, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1472829940, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨466012594, 573308928⟩, false, 18, 18⟩,
     ⟨⟨3145585042, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r47997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14155132690 17414258688 :=
  path (face J) hinv route9r47997 (by decide +kernel)

/-- Row (2,9), `t = 48414 + 59049z`: buyer `14278110994 + 17414258688z`. -/
def route9r48414 : Chain :=
  ⟨⟨14278110994, 17414258688⟩, 15,
    [⟨⟨12691654219, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨990417115, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨3961668619, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7520980276, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r48414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14278110994 17414258688 :=
  path (face J) hinv route9r48414 (by decide +kernel)

/-- Row (2,9), `t = 48528 + 59049z`: buyer `14311730962 + 17414258688z`. -/
def route9r48528 : Chain :=
  ⟨⟨14311730962, 17414258688⟩, 15,
    [⟨⟨7941993940, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1675264276, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨4467371410, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨3180384658, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r48528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14311730962 17414258688 :=
  path (face J) hinv route9r48528 (by decide +kernel)

/-- Row (2,9), `t = 48879 + 59049z`: buyer `14415245074 + 17414258688z`. -/
def route9r48879 : Chain :=
  ⟨⟨14415245074, 17414258688⟩, 15,
    [⟨⟨3999718459, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨999929611, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨26365330, 31850496⟩, false, 17, 17⟩,
     ⟨⟨3203387794, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r48879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14415245074 17414258688 :=
  path (face J) hinv route9r48879 (by decide +kernel)

/-- Row (2,9), `t = 49150 + 59049z`: buyer `14495166226 + 17414258688z`. -/
def route9r49150 : Chain :=
  ⟨⟨14495166226, 17414258688⟩, 15,
    [⟨⟨9049260916, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4021893739, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r49150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14495166226 17414258688 :=
  path (face J) hinv route9r49150 (by decide +kernel)

/-- Row (2,9), `t = 49266 + 59049z`: buyer `14529376018 + 17414258688z`. -/
def route9r49266 : Chain :=
  ⟨⟨14529376018, 17414258688⟩, 15,
    [⟨⟨8062771483, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3228750226, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r49266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14529376018 17414258688 :=
  path (face J) hinv route9r49266 (by decide +kernel)

/-- Row (2,9), `t = 50166 + 59049z`: buyer `14794796818 + 17414258688z`. -/
def route9r50166 : Chain :=
  ⟨⟨14794796818, 17414258688⟩, 15,
    [⟨⟨8210061172, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨128282203, 150994944⟩, false, 24, 24⟩,
     ⟨⟨3287732626, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r50166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14794796818 17414258688 :=
  path (face J) hinv route9r50166 (by decide +kernel)

/-- Row (2,9), `t = 50255 + 59049z`: buyer `14821043986 + 17414258688z`. -/
def route9r50255 : Chain :=
  ⟨⟨14821043986, 17414258688⟩, 15,
    [⟨⟨8782840882, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2195710219, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨487935604, 573308928⟩, true, 18, 18⟩,
     ⟨⟨8224626484, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r50255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14821043986 17414258688 :=
  path (face J) hinv route9r50255 (by decide +kernel)

/-- Row (2,9), `t = 50339 + 59049z`: buyer `14845816594 + 17414258688z`. -/
def route9r50339 : Chain :=
  ⟨⟨14845816594, 17414258688⟩, 15,
    [⟨⟨5865013963, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨7422908338, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨11730027979, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨3089390068, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨4119186763, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4634085106, 5435817984⟩, false, 26, 26⟩], 15⟩

theorem row9r50339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14845816594 17414258688 :=
  path (face J) hinv route9r50339 (by decide +kernel)

/-- Row (2,9), `t = 50493 + 59049z`: buyer `14891233042 + 17414258688z`. -/
def route9r50493 : Chain :=
  ⟨⟨14891233042, 17414258688⟩, 15,
    [⟨⟨13236651595, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨4131787915, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4131788212, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r50493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14891233042 17414258688 :=
  path (face J) hinv route9r50493 (by decide +kernel)

/-- Row (2,9), `t = 51371 + 59049z`: buyer `15150165778 + 17414258688z`. -/
def route9r51371 : Chain :=
  ⟨⟨15150165778, 17414258688⟩, 15,
    [⟨⟨4729086955, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4203632404, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6305452372, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1773408475, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1050908212, 1207959552⟩, false, 27, 27⟩], 15⟩

theorem row9r51371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15150165778 17414258688 :=
  path (face J) hinv route9r51371 (by decide +kernel)

/-- Row (2,9), `t = 51422 + 59049z`: buyer `15165206290 + 17414258688z`. -/
def route9r51422 : Chain :=
  ⟨⟨15165206290, 17414258688⟩, 15,
    [⟨⟨7988256811, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨7988256532, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3550336660, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨9467564203, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨9467564212, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2103903028, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r51422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15165206290 17414258688 :=
  path (face J) hinv route9r51422 (by decide +kernel)

/-- Row (2,9), `t = 51462 + 59049z`: buyer `15177002770 + 17414258688z`. -/
def route9r51462 : Chain :=
  ⟨⟨15177002770, 17414258688⟩, 15,
    [⟨⟨8422158322, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14212392148, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4737464020, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨3372667282, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r51462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15177002770 17414258688 :=
  path (face J) hinv route9r51462 (by decide +kernel)

/-- Row (2,9), `t = 51494 + 59049z`: buyer `15186439954 + 17414258688z`. -/
def route9r51494 : Chain :=
  ⟨⟨15186439954, 17414258688⟩, 15,
    [⟨⟨9480819700, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1499895307, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨8427395314, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10665921970, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3555307387, 4076863488⟩, false, 24, 24⟩], 15⟩

theorem row9r51494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15186439954 17414258688 :=
  path (face J) hinv route9r51494 (by decide +kernel)

/-- Row (2,9), `t = 52151 + 59049z`: buyer `15380197138 + 17414258688z`. -/
def route9r52151 : Chain :=
  ⟨⟨15380197138, 17414258688⟩, 15,
    [⟨⟨8101503019, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨8101502740, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨133358068, 150994944⟩, true, 24, 24⟩,
     ⟨⟨6401187604, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4267458379, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r52151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15380197138 17414258688 :=
  path (face J) hinv route9r52151 (by decide +kernel)

/-- Row (2,9), `t = 52425 + 59049z`: buyer `15461003026 + 17414258688z`. -/
def route9r52425 : Chain :=
  ⟨⟨15461003026, 17414258688⟩, 15,
    [⟨⟨2144939572, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨50272084, 56623104⟩, false, 21, 21⟩,
     ⟨⟨7239180052, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨254502100, 286654464⟩, false, 17, 17⟩,
     ⟨⟨3435778450, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r52425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15461003026 17414258688 :=
  path (face J) hinv route9r52425 (by decide +kernel)

/-- Row (2,9), `t = 52631 + 59049z`: buyer `15521754898 + 17414258688z`. -/
def route9r52631 : Chain :=
  ⟨⟨15521754898, 17414258688⟩, 15,
    [⟨⟨9198076978, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨8613471259, 9663676416⟩, true, 30, 30⟩], 15⟩

theorem row9r52631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15521754898 17414258688 :=
  path (face J) hinv route9r52631 (by decide +kernel)

/-- Row (2,9), `t = 52788 + 59049z`: buyer `15568056082 + 17414258688z`. -/
def route9r52788 : Chain :=
  ⟨⟨15568056082, 17414258688⟩, 15,
    [⟨⟨13838272075, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨6479373844, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨539947819, 603979776⟩, false, 26, 26⟩,
     ⟨⟨8200457524, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r52788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15568056082 17414258688 :=
  path (face J) hinv route9r52788 (by decide +kernel)

/-- Row (2,9), `t = 53094 + 59049z`: buyer `15658299154 + 17414258688z`. -/
def route9r53094 : Chain :=
  ⟨⟨15658299154, 17414258688⟩, 15,
    [⟨⟨13918488139, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨1086155371, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨4027339, 4478976⟩, true, 11, 11⟩,
     ⟨⟨48328084, 53747712⟩, false, 13, 13⟩,
     ⟨⟨14663098612, 16307453952⟩, false, 26, 26⟩], 15⟩

theorem row9r53094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15658299154 17414258688 :=
  path (face J) hinv route9r53094 (by decide +kernel)

/-- Row (2,9), `t = 53100 + 59049z`: buyer `15660068626 + 17414258688z`. -/
def route9r53100 : Chain :=
  ⟨⟨15660068626, 17414258688⟩, 15,
    [⟨⟨8690225554, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨38189467, 42467328⟩, false, 19, 19⟩,
     ⟨⟨3480015250, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r53100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15660068626 17414258688 :=
  path (face J) hinv route9r53100 (by decide +kernel)

/-- Row (2,9), `t = 53108 + 59049z`: buyer `15662427922 + 17414258688z`. -/
def route9r53108 : Chain :=
  ⟨⟨15662427922, 17414258688⟩, 15,
    [⟨⟨7333482484, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4888988308, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨4345767316, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨687513970, 764411904⟩, true, 20, 20⟩,
     ⟨⟨2750055931, 3057647616⟩, false, 22, 22⟩], 15⟩

theorem row9r53108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15662427922 17414258688 :=
  path (face J) hinv route9r53108 (by decide +kernel)

/-- Row (2,9), `t = 53181 + 59049z`: buyer `15683956498 + 17414258688z`. -/
def route9r53181 : Chain :=
  ⟨⟨15683956498, 17414258688⟩, 15,
    [⟨⟨8703481627, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3485323666, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r53181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15683956498 17414258688 :=
  path (face J) hinv route9r53181 (by decide +kernel)

/-- Row (2,9), `t = 53371 + 59049z`: buyer `15739989778 + 17414258688z`. -/
def route9r53371 : Chain :=
  ⟨⟨15739989778, 17414258688⟩, 15,
    [⟨⟨5527348948, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨8734576114, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r53371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15739989778 17414258688 :=
  path (face J) hinv route9r53371 (by decide +kernel)

/-- Row (2,9), `t = 53450 + 59049z`: buyer `15763287826 + 17414258688z`. -/
def route9r53450 : Chain :=
  ⟨⟨15763287826, 17414258688⟩, 15,
    [⟨⟨8747504875, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r53450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15763287826 17414258688 :=
  path (face J) hinv route9r53450 (by decide +kernel)

/-- Row (2,9), `t = 53505 + 59049z`: buyer `15779507986 + 17414258688z`. -/
def route9r53505 : Chain :=
  ⟨⟨15779507986, 17414258688⟩, 15,
    [⟨⟨14776603732, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1094563243, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨136820395, 150994944⟩, false, 24, 24⟩,
     ⟨⟨3506557330, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r53505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15779507986 17414258688 :=
  path (face J) hinv route9r53505 (by decide +kernel)

/-- Row (2,9), `t = 53895 + 59049z`: buyer `15894523666 + 17414258688z`. -/
def route9r53895 : Chain :=
  ⟨⟨15894523666, 17414258688⟩, 15,
    [⟨⟨14128465483, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨4961436436, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨8820331444, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r53895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15894523666 17414258688 :=
  path (face J) hinv route9r53895 (by decide +kernel)

/-- Row (2,9), `t = 54081 + 59049z`: buyer `15949377298 + 17414258688z`. -/
def route9r54081 : Chain :=
  ⟨⟨15949377298, 17414258688⟩, 15,
    [⟨⟨8850771316, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6638078386, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3544306066, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r54081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15949377298 17414258688 :=
  path (face J) hinv route9r54081 (by decide +kernel)

/-- Row (2,9), `t = 54269 + 59049z`: buyer `16004820754 + 17414258688z`. -/
def route9r54269 : Chain :=
  ⟨⟨16004820754, 17414258688⟩, 15,
    [⟨⟨3161446075, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨8881538491, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r54269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16004820754 17414258688 :=
  path (face J) hinv route9r54269 (by decide +kernel)

/-- Row (2,9), `t = 54334 + 59049z`: buyer `16023990034 + 17414258688z`. -/
def route9r54334 : Chain :=
  ⟨⟨16023990034, 17414258688⟩, 15,
    [⟨⟨10003698091, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3334565908, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨4446088084, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2223044020, 2415919104⟩, false, 28, 28⟩], 15⟩

theorem row9r54334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16023990034 17414258688 :=
  path (face J) hinv route9r54334 (by decide +kernel)

/-- Row (2,9), `t = 54338 + 59049z`: buyer `16025169682 + 17414258688z`. -/
def route9r54338 : Chain :=
  ⟨⟨16025169682, 17414258688⟩, 15,
    [⟨⟨8441241643, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨277900948, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1406873620, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨6669623026, 7247757312⟩, false, 28, 28⟩], 15⟩

theorem row9r54338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16025169682 17414258688 :=
  path (face J) hinv route9r54338 (by decide +kernel)

/-- Row (2,9), `t = 54451 + 59049z`: buyer `16058494738 + 17414258688z`. -/
def route9r54451 : Chain :=
  ⟨⟨16058494738, 17414258688⟩, 15,
    [⟨⟨8911323739, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r54451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16058494738 17414258688 :=
  path (face J) hinv route9r54451 (by decide +kernel)

/-- Row (2,9), `t = 55191 + 59049z`: buyer `16276729618 + 17414258688z`. -/
def route9r55191 : Chain :=
  ⟨⟨16276729618, 17414258688⟩, 15,
    [⟨⟨14468204107, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨8573750578, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1905277906, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨9032428594, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r55191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16276729618 17414258688 :=
  path (face J) hinv route9r55191 (by decide +kernel)

/-- Row (2,9), `t = 55589 + 59049z`: buyer `16394104594 + 17414258688z`. -/
def route9r55589 : Chain :=
  ⟨⟨16394104594, 17414258688⟩, 15,
    [⟨⟨4548781684, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5757051826, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨1705793131, 1811939328⟩, false, 26, 26⟩], 15⟩

theorem row9r55589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16394104594 17414258688 :=
  path (face J) hinv route9r55589 (by decide +kernel)

/-- Row (2,9), `t = 55818 + 59049z`: buyer `16461639442 + 17414258688z`. -/
def route9r55818 : Chain :=
  ⟨⟨16461639442, 17414258688⟩, 15,
    [⟨⟨9135040411, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3658142098, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r55818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16461639442 17414258688 :=
  path (face J) hinv route9r55818 (by decide +kernel)

/-- Row (2,9), `t = 55907 + 59049z`: buyer `16487886610 + 17414258688z`. -/
def route9r55907 : Chain :=
  ⟨⟨16487886610, 17414258688⟩, 15,
    [⟨⟨9149605723, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r55907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16487886610 17414258688 :=
  path (face J) hinv route9r55907 (by decide +kernel)

/-- Row (2,9), `t = 55908 + 59049z`: buyer `16488181522 + 17414258688z`. -/
def route9r55908 : Chain :=
  ⟨⟨16488181522, 17414258688⟩, 15,
    [⟨⟨4574884690, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13724654068, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3664040338, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r55908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16488181522 17414258688 :=
  path (face J) hinv route9r55908 (by decide +kernel)

/-- Row (2,9), `t = 56426 + 59049z`: buyer `16640945938 + 17414258688z`. -/
def route9r56426 : Chain :=
  ⟨⟨16640945938, 17414258688⟩, 15,
    [⟨⟨11687468203, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4617271387, 4831838208⟩, true, 29, 29⟩], 15⟩

theorem row9r56426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16640945938 17414258688 :=
  path (face J) hinv route9r56426 (by decide +kernel)

/-- Row (2,9), `t = 56433 + 59049z`: buyer `16643010322 + 17414258688z`. -/
def route9r56433 : Chain :=
  ⟨⟨16643010322, 17414258688⟩, 15,
    [⟨⟨14793786955, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨8766688114, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1948152916, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1154461042, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨8766688564, 9172942848⟩, false, 22, 22⟩], 15⟩

theorem row9r56433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16643010322 17414258688 :=
  path (face J) hinv route9r56433 (by decide +kernel)

/-- Row (2,9), `t = 56637 + 59049z`: buyer `16703172370 + 17414258688z`. -/
def route9r56637 : Chain :=
  ⟨⟨16703172370, 17414258688⟩, 15,
    [⟨⟨9269074027, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7820781211, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨3711816082, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r56637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16703172370 17414258688 :=
  path (face J) hinv route9r56637 (by decide +kernel)

/-- Row (2,9), `t = 56997 + 59049z`: buyer `16809340690 + 17414258688z`. -/
def route9r56997 : Chain :=
  ⟨⟨16809340690, 17414258688⟩, 15,
    [⟨⟨15740982964, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9327989908, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9327989323, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3735409042, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r56997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16809340690 17414258688 :=
  path (face J) hinv route9r56997 (by decide +kernel)

/-- Row (2,9), `t = 56999 + 59049z`: buyer `16809930514 + 17414258688z`. -/
def route9r56999 : Chain :=
  ⟨⟨16809930514, 17414258688⟩, 15,
    [⟨⟨9328317211, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r56999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16809930514 17414258688 :=
  path (face J) hinv route9r56999 (by decide +kernel)

/-- Row (2,9), `t = 57011 + 59049z`: buyer `16813469458 + 17414258688z`. -/
def route9r57011 : Chain :=
  ⟨⟨16813469458, 17414258688⟩, 15,
    [⟨⟨8856477739, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2332570267, 2415919104⟩, true, 28, 28⟩], 15⟩

theorem row9r57011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16813469458 17414258688 :=
  path (face J) hinv route9r57011 (by decide +kernel)

/-- Row (2,9), `t = 57456 + 59049z`: buyer `16944705298 + 17414258688z`. -/
def route9r57456 : Chain :=
  ⟨⟨16944705298, 17414258688⟩, 15,
    [⟨⟨9403107643, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1487601010, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨330578002, 339738624⟩, true, 22, 22⟩,
     ⟨⟨9403107508, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3765490066, 3869835264⟩, false, 16, 16⟩], 15⟩

theorem row9r57456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16944705298 17414258688 :=
  path (face J) hinv route9r57456 (by decide +kernel)

/-- Row (2,9), `t = 57468 + 59049z`: buyer `16948244242 + 17414258688z`. -/
def route9r57468 : Chain :=
  ⟨⟨16948244242, 17414258688⟩, 15,
    [⟨⟨1175633938, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨52309396, 53747712⟩, false, 13, 13⟩,
     ⟨⟨15871058164, 16307453952⟩, false, 26, 26⟩], 15⟩

theorem row9r57468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16948244242 17414258688 :=
  path (face J) hinv route9r57468 (by decide +kernel)

/-- Row (2,9), `t = 57739 + 59049z`: buyer `17028165394 + 17414258688z`. -/
def route9r57739 : Chain :=
  ⟨⟨17028165394, 17414258688⟩, 15,
    [⟨⟨5979712402, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨9449422066, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r57739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17028165394 17414258688 :=
  path (face J) hinv route9r57739 (by decide +kernel)

/-- Row (2,9), `t = 57899 + 59049z`: buyer `17075351314 + 17414258688z`. -/
def route9r57899 : Chain :=
  ⟨⟨17075351314, 17414258688⟩, 15,
    [⟨⟨9475606900, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨41640850, 42467328⟩, false, 19, 19⟩,
     ⟨⟨5996282491, 6115295232⟩, false, 23, 23⟩], 15⟩

theorem row9r57899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17075351314 17414258688 :=
  path (face J) hinv route9r57899 (by decide +kernel)

/-- Row (2,9), `t = 58157 + 59049z`: buyer `17151438610 + 17414258688z`. -/
def route9r58157 : Chain :=
  ⟨⟨17151438610, 17414258688⟩, 15,
    [⟨⟨3387938491, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨4758914971, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r58157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17151438610 17414258688 :=
  path (face J) hinv route9r58157 (by decide +kernel)

/-- Row (2,9), `t = 58181 + 59049z`: buyer `17158516498 + 17414258688z`. -/
def route9r58181 : Chain :=
  ⟨⟨17158516498, 17414258688⟩, 15,
    [⟨⟨6025487275, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨669498571, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1129778866, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨4760878834, 4831838208⟩, false, 29, 29⟩], 15⟩

theorem row9r58181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17158516498 17414258688 :=
  path (face J) hinv route9r58181 (by decide +kernel)

/-- Row (2,9), `t = 58455 + 59049z`: buyer `17239322386 + 17414258688z`. -/
def route9r58455 : Chain :=
  ⟨⟨17239322386, 17414258688⟩, 15,
    [⟨⟨9566599195, 9663676416⟩, false, 30, 30⟩], 15⟩

theorem row9r58455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17239322386 17414258688 :=
  path (face J) hinv route9r58455 (by decide +kernel)

end CollatzConjecture.UnifiedTernary59049Row9
