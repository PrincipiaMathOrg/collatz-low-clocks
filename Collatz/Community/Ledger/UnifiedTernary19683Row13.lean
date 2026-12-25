import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-19683 lines on row (2,13): 267 new classes

Formalizes the 267 new exact face-price Bottom-helper paths of
n-7e4899d181 on row (2,13) (t = 98, 114, 155, 233, 235, 272, 363, 424, 508, 592, 606, 640, 643, 653, 682, 727, 788, 970, 1076, 1106, 1169, 1442, 1549, 1550, 1572, 1766, 1910, 1948, 2039, 2267, 2396, 2420, 2443, 2729, 2747, 2911, 2963, 3047, 3179, 3218, 3396, 3413, 3452, 3478, 3745, 3805, 3807, 3836, 3927, 3935, 4117, 4142, 4162, 4206, 4324, 4336, 4397, 4435, 4526, 4570, 4852, 4943, 4960, 4967, 5051, 5058, 5142, 5159, 5246, 5249, 5341, 5431, 5458, 5504, 5522, 5656, 6095, 6110, 6122, 6144, 6149, 6187, 6234, 6338, 6356, 6376, 6422, 6538, 6719, 6754, 6757, 6817, 6884, 6946, 6992, 7204, 7214, 7243, 7373, 7445, 7477, 7627, 7687, 7718, 7862, 7930, 7969, 8044, 8317, 8408, 8435, 8552, 8582, 8617, 8690, 8734, 8767, 8840, 8842, 8858, 8870, 8916, 8949, 9052, 9145, 9146, 9310, 9388, 9689, 9803, 9874, 9977, 10031, 10076, 10213, 10238, 10253, 10349, 10368, 10454, 10511, 10577, 10675, 10766, 10783, 10811, 10857, 10874, 10955, 10965, 11164, 11320, 11345, 11398, 11437, 11527, 11528, 11619, 11684, 12017, 12061, 12100, 12108, 12154, 12191, 12199, 12217, 12335, 12381, 12707, 12815, 12934, 12954, 13025, 13033, 13088, 13105, 13116, 13268, 13286, 13287, 13378, 13450, 13468, 13480, 13685, 13958, 14041, 14095, 14132, 14186, 14208, 14231, 14302, 14322, 14368, 14393, 14483, 14504, 14518, 14557, 14609, 14648, 14665, 14693, 14700, 14756, 14966, 15090, 15098, 15371, 15409, 15482, 15505, 15664, 15733, 15817, 15854, 15990, 16061, 16172, 16250, 16816, 16895, 16927, 16929, 16970, 16987, 17078, 17164, 17168, 17183, 17219, 17328, 17365, 17407, 17441, 17624, 17893, 17923, 17931, 17977, 18002, 18130, 18180, 18250, 18272, 18275, 18287, 18400, 18472, 18503, 18735, 18757, 18848, 18896, 18939, 19253, 19291, 19292, 19333, 19351, 19364, 19370, 19515, 19615, 19637 mod 19683), each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
267 whole ternary progressions only (each 1/19683 of its row
parameter, not lifts of the 1183 mod-6561 classes, whose 3549
lifts are excluded; parents 3807, 5058 mod 6561 have all three
lifts paid by separate certificates, no mod-6561 certificate):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary19683Row13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,13), `t = 98 + 19683z`: buyer `466644754 + 92876046336z`. -/
def route13r98 : Chain :=
  ⟨⟨466644754, 92876046336⟩, 19,
    [⟨⟨393731506, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨48554002, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨72830836, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨291323314, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨388432027, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r98_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 466644754 92876046336 :=
  path (face J) hinv route13r98 (by decide +kernel)

/-- Row (2,13), `t = 114 + 19683z`: buyer `542142226 + 92876046336z`. -/
def route13r114 : Chain :=
  ⟨⟨542142226, 92876046336⟩, 19,
    [⟨⟨457432498, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨126921268, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨451275634, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨190381906, 32614907904⟩, false, 27, 27⟩], 19⟩

theorem row13r114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 542142226 92876046336 :=
  path (face J) hinv route13r114 (by decide +kernel)

/-- Row (2,13), `t = 155 + 19683z`: buyer `735604498 + 92876046336z`. -/
def route13r155 : Chain :=
  ⟨⟨735604498, 92876046336⟩, 19,
    [⟨⟨114808564, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨38269522, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 735604498 92876046336 :=
  path (face J) hinv route13r155 (by decide +kernel)

/-- Row (2,13), `t = 233 + 19683z`: buyer `1103654674 + 92876046336z`. -/
def route13r233 : Chain :=
  ⟨⟨1103654674, 92876046336⟩, 19,
    [⟨⟨931208626, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨229668724, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1033509268, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1103654674 92876046336 :=
  path (face J) hinv route13r233 (by decide +kernel)

/-- Row (2,13), `t = 235 + 19683z`: buyer `1113091858 + 92876046336z`. -/
def route13r235 : Chain :=
  ⟨⟨1113091858, 92876046336⟩, 19,
    [⟨⟨586319986, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨231632587, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨926530354, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1113091858 92876046336 :=
  path (face J) hinv route13r235 (by decide +kernel)

/-- Row (2,13), `t = 272 + 19683z`: buyer `1287679762 + 92876046336z`. -/
def route13r272 : Chain :=
  ⟨⟨1287679762, 92876046336⟩, 19,
    [⟨⟨1086479794, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨1071856171, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1071856180, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1287679762 92876046336 :=
  path (face J) hinv route13r272 (by decide +kernel)

/-- Row (2,13), `t = 363 + 19683z`: buyer `1717071634 + 92876046336z`. -/
def route13r363 : Chain :=
  ⟨⟨1717071634, 92876046336⟩, 19,
    [⟨⟨267989842, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1429279156, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1717071634 92876046336 :=
  path (face J) hinv route13r363 (by decide +kernel)

/-- Row (2,13), `t = 424 + 19683z`: buyer `2004905746 + 92876046336z`. -/
def route13r424 : Chain :=
  ⟨⟨2004905746, 92876046336⟩, 19,
    [⟨⟨1668870379, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2004905746 92876046336 :=
  path (face J) hinv route13r424 (by decide +kernel)

/-- Row (2,13), `t = 508 + 19683z`: buyer `2401267474 + 92876046336z`. -/
def route13r508 : Chain :=
  ⟨⟨2401267474, 92876046336⟩, 19,
    [⟨⟨499699819, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1200633778, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨948648907, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2248649236, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨1124324596, 43486543872⟩, false, 29, 29⟩], 19⟩

theorem row13r508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2401267474 92876046336 :=
  path (face J) hinv route13r508 (by decide +kernel)

/-- Row (2,13), `t = 592 + 19683z`: buyer `2797629202 + 92876046336z`. -/
def route13r592 : Chain :=
  ⟨⟨2797629202, 92876046336⟩, 19,
    [⟨⟨1164364084, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨40934674, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨327477394, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1964864404, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2797629202 92876046336 :=
  path (face J) hinv route13r592 (by decide +kernel)

/-- Row (2,13), `t = 606 + 19683z`: buyer `2863689490 + 92876046336z`. -/
def route13r606 : Chain :=
  ⟨⟨2863689490, 92876046336⟩, 19,
    [⟨⟨2545501771, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2383716331, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2863689490 92876046336 :=
  path (face J) hinv route13r606 (by decide +kernel)

/-- Row (2,13), `t = 640 + 19683z`: buyer `3024121618 + 92876046336z`. -/
def route13r640 : Chain :=
  ⟨⟨3024121618, 92876046336⟩, 19,
    [⟨⟨314657371, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨796476475, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3024121618 92876046336 :=
  path (face J) hinv route13r640 (by decide +kernel)

/-- Row (2,13), `t = 643 + 19683z`: buyer `3038277394 + 92876046336z`. -/
def route13r643 : Chain :=
  ⟨⟨3038277394, 92876046336⟩, 19,
    [⟨⟨2529042139, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1896781618, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r643_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3038277394 92876046336 :=
  path (face J) hinv route13r643 (by decide +kernel)

/-- Row (2,13), `t = 653 + 19683z`: buyer `3085463314 + 92876046336z`. -/
def route13r653 : Chain :=
  ⟨⟨3085463314, 92876046336⟩, 19,
    [⟨⟨1444679668, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨963119764, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨321039892, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨135438706, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨541754875, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3085463314 92876046336 :=
  path (face J) hinv route13r653 (by decide +kernel)

/-- Row (2,13), `t = 682 + 19683z`: buyer `3222302482 + 92876046336z`. -/
def route13r682 : Chain :=
  ⟨⟨3222302482, 92876046336⟩, 19,
    [⟨⟨754375339, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2682223435, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3017501362, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3222302482 92876046336 :=
  path (face J) hinv route13r682 (by decide +kernel)

/-- Row (2,13), `t = 727 + 19683z`: buyer `3434639122 + 92876046336z`. -/
def route13r727 : Chain :=
  ⟨⟨3434639122, 92876046336⟩, 19,
    [⟨⟨357371380, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1608171220, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨536057074, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2858971060, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3434639122 92876046336 :=
  path (face J) hinv route13r727 (by decide +kernel)

/-- Row (2,13), `t = 788 + 19683z`: buyer `3722473234 + 92876046336z`. -/
def route13r788 : Chain :=
  ⟨⟨3722473234, 92876046336⟩, 19,
    [⟨⟨1470606706, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨36311275, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3098562283, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3722473234 92876046336 :=
  path (face J) hinv route13r788 (by decide +kernel)

/-- Row (2,13), `t = 970 + 19683z`: buyer `4581256978 + 92876046336z`. -/
def route13r970 : Chain :=
  ⟨⟨4581256978, 92876046336⟩, 19,
    [⟨⟨3813408235, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4581256978 92876046336 :=
  path (face J) hinv route13r970 (by decide +kernel)

/-- Row (2,13), `t = 1076 + 19683z`: buyer `5081427730 + 92876046336z`. -/
def route13r1076 : Chain :=
  ⟨⟨5081427730, 92876046336⟩, 19,
    [⟨⟨892212274, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4229747083, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r1076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5081427730 92876046336 :=
  path (face J) hinv route13r1076 (by decide +kernel)

/-- Row (2,13), `t = 1106 + 19683z`: buyer `5222985490 + 92876046336z`. -/
def route13r1106 : Chain :=
  ⟨⟨5222985490, 92876046336⟩, 19,
    [⟨⟨515850418, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨128962603, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨3260684107, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4347578836, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r1106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5222985490 92876046336 :=
  path (face J) hinv route13r1106 (by decide +kernel)

/-- Row (2,13), `t = 1169 + 19683z`: buyer `5520256786 + 92876046336z`. -/
def route13r1169 : Chain :=
  ⟨⟨5520256786, 92876046336⟩, 19,
    [⟨⟨2297512747, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨646175467, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2584701874, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2297512756, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r1169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5520256786 92876046336 :=
  path (face J) hinv route13r1169 (by decide +kernel)

/-- Row (2,13), `t = 1442 + 19683z`: buyer `6808432402 + 92876046336z`. -/
def route13r1442 : Chain :=
  ⟨⟨6808432402, 92876046336⟩, 19,
    [⟨⟨2833647220, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1062617707, 14495514624⟩, false, 29, 29⟩], 19⟩

theorem row13r1442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6808432402 92876046336 :=
  path (face J) hinv route13r1442 (by decide +kernel)

/-- Row (2,13), `t = 1549 + 19683z`: buyer `7313321746 + 92876046336z`. -/
def route13r1549 : Chain :=
  ⟨⟨7313321746, 92876046336⟩, 19,
    [⟨⟨5778427060, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1625182642, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨1712126386, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3043780507, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r1549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7313321746 92876046336 :=
  path (face J) hinv route13r1549 (by decide +kernel)

/-- Row (2,13), `t = 1550 + 19683z`: buyer `7318040338 + 92876046336z`. -/
def route13r1550 : Chain :=
  ⟨⟨7318040338, 92876046336⟩, 19,
    [⟨⟨3854770219, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7146523, 90699264⟩, false, 9, 9⟩,
     ⟨⟨3045744091, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨761436091, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3045744370, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r1550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7318040338 92876046336 :=
  path (face J) hinv route13r1550 (by decide +kernel)

/-- Row (2,13), `t = 1572 + 19683z`: buyer `7421849362 + 92876046336z`. -/
def route13r1572 : Chain :=
  ⟨⟨7421849362, 92876046336⟩, 19,
    [⟨⟨4633424011, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4633424020, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1544474674, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2606301010, 32614907904⟩, false, 27, 27⟩], 19⟩

theorem row13r1572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7421849362 92876046336 :=
  path (face J) hinv route13r1572 (by decide +kernel)

/-- Row (2,13), `t = 1766 + 19683z`: buyer `8337256210 + 92876046336z`. -/
def route13r1766 : Chain :=
  ⟨⟨8337256210, 92876046336⟩, 19,
    [⟨⟨7807361995, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1646865451, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨487960075, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨6939877339, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r1766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8337256210 92876046336 :=
  path (face J) hinv route13r1766 (by decide +kernel)

/-- Row (2,13), `t = 1910 + 19683z`: buyer `9016733458 + 92876046336z`. -/
def route13r1910 : Chain :=
  ⟨⟨9016733458, 92876046336⟩, 19,
    [⟨⟨7607868850, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨2110913362, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7505469739, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r1910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9016733458 92876046336 :=
  path (face J) hinv route13r1910 (by decide +kernel)

/-- Row (2,13), `t = 1948 + 19683z`: buyer `9196039954 + 92876046336z`. -/
def route13r1948 : Chain :=
  ⟨⟨9196039954, 92876046336⟩, 19,
    [⟨⟨908250859, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨7654723291, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r1948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9196039954 92876046336 :=
  path (face J) hinv route13r1948 (by decide +kernel)

/-- Row (2,13), `t = 2039 + 19683z`: buyer `9625431826 + 92876046336z`. -/
def route13r2039 : Chain :=
  ⟨⟨9625431826, 92876046336⟩, 19,
    [⟨⟨5703959602, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨8012146267, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r2039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9625431826 92876046336 :=
  path (face J) hinv route13r2039 (by decide +kernel)

/-- Row (2,13), `t = 2267 + 19683z`: buyer `10701270802 + 92876046336z`. -/
def route13r2267 : Chain :=
  ⟨⟨10701270802, 92876046336⟩, 19,
    [⟨⟨9029197234, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨3170746900, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8907667570, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r2267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10701270802 92876046336 :=
  path (face J) hinv route13r2267 (by decide +kernel)

/-- Row (2,13), `t = 2396 + 19683z`: buyer `11309969170 + 92876046336z`. -/
def route13r2396 : Chain :=
  ⟨⟨11309969170, 92876046336⟩, 19,
    [⟨⟨5295568555, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨93086155, 764411904⟩, false, 20, 20⟩,
     ⟨⟨2647784395, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1176793012, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r2396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11309969170 92876046336 :=
  path (face J) hinv route13r2396 (by decide +kernel)

/-- Row (2,13), `t = 2420 + 19683z`: buyer `11423215378 + 92876046336z`. -/
def route13r2420 : Chain :=
  ⟨⟨11423215378, 92876046336⟩, 19,
    [⟨⟨2377152370, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10697185684, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r2420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11423215378 92876046336 :=
  path (face J) hinv route13r2420 (by decide +kernel)

/-- Row (2,13), `t = 2443 + 19683z`: buyer `11531742994 + 92876046336z`. -/
def route13r2443 : Chain :=
  ⟨⟨11531742994, 92876046336⟩, 19,
    [⟨⟨4799473588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨899901298, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨224975323, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2699703892, 21743271936⟩, false, 28, 28⟩], 19⟩

theorem row13r2443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11531742994 92876046336 :=
  path (face J) hinv route13r2443 (by decide +kernel)

/-- Row (2,13), `t = 2729 + 19683z`: buyer `12881260306 + 92876046336z`. -/
def route13r2729 : Chain :=
  ⟨⟨12881260306, 92876046336⟩, 19,
    [⟨⟨3392595307, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨670142251, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨10722276523, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r2729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12881260306 92876046336 :=
  path (face J) hinv route13r2729 (by decide +kernel)

/-- Row (2,13), `t = 2747 + 19683z`: buyer `12966194962 + 92876046336z`. -/
def route13r2747 : Chain :=
  ⟨⟨12966194962, 92876046336⟩, 19,
    [⟨⟨4553286571, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5396487787, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r2747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12966194962 92876046336 :=
  path (face J) hinv route13r2747 (by decide +kernel)

/-- Row (2,13), `t = 2911 + 19683z`: buyer `13740044050 + 92876046336z`. -/
def route13r2911 : Chain :=
  ⟨⟨13740044050, 92876046336⟩, 19,
    [⟨⟨536115115, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨339260347, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨11437122475, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r2911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13740044050 92876046336 :=
  path (face J) hinv route13r2911 (by decide +kernel)

/-- Row (2,13), `t = 2963 + 19683z`: buyer `13985410834 + 92876046336z`. -/
def route13r2963 : Chain :=
  ⟨⟨13985410834, 92876046336⟩, 19,
    [⟨⟨11800190386, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨1637066836, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14388283, 95551488⟩, false, 17, 17⟩,
     ⟨⟨2910341044, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r2963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13985410834 92876046336 :=
  path (face J) hinv route13r2963 (by decide +kernel)

/-- Row (2,13), `t = 3047 + 19683z`: buyer `14381772562 + 92876046336z`. -/
def route13r3047 : Chain :=
  ⟨⟨14381772562, 92876046336⟩, 19,
    [⟨⟨5050389259, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨8978469778, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨748205812, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11971293076, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r3047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14381772562 92876046336 :=
  path (face J) hinv route13r3047 (by decide +kernel)

/-- Row (2,13), `t = 3179 + 19683z`: buyer `15004626706 + 92876046336z`. -/
def route13r3179 : Chain :=
  ⟨⟨15004626706, 92876046336⟩, 19,
    [⟨⟨9367314580, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3122438194, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r3179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15004626706 92876046336 :=
  path (face J) hinv route13r3179 (by decide +kernel)

/-- Row (2,13), `t = 3218 + 19683z`: buyer `15188651794 + 92876046336z`. -/
def route13r3218 : Chain :=
  ⟨⟨15188651794, 92876046336⟩, 19,
    [⟨⟨6000455026, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3555825202, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6321467026, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r3218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15188651794 92876046336 :=
  path (face J) hinv route13r3218 (by decide +kernel)

/-- Row (2,13), `t = 3396 + 19683z`: buyer `16028561170 + 92876046336z`. -/
def route13r3396 : Chain :=
  ⟨⟨16028561170, 92876046336⟩, 19,
    [⟨⟨14247609931, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1876228498, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6671034676, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13342069108, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r3396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16028561170 92876046336 :=
  path (face J) hinv route13r3396 (by decide +kernel)

/-- Row (2,13), `t = 3413 + 19683z`: buyer `16108777234 + 92876046336z`. -/
def route13r3413 : Chain :=
  ⟨⟨16108777234, 92876046336⟩, 19,
    [⟨⟨7645376692, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨6704420212, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15084945739, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨11313709291, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨10056630322, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r3413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16108777234 92876046336 :=
  path (face J) hinv route13r3413 (by decide +kernel)

/-- Row (2,13), `t = 3452 + 19683z`: buyer `16292802322 + 92876046336z`. -/
def route13r3452 : Chain :=
  ⟨⟨16292802322, 92876046336⟩, 19,
    [⟨⟨10171516276, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3814318612, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3390505426, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r3452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16292802322 92876046336 :=
  path (face J) hinv route13r3452 (by decide +kernel)

/-- Row (2,13), `t = 3478 + 19683z`: buyer `16415485714 + 92876046336z`. -/
def route13r3478 : Chain :=
  ⟨⟨16415485714, 92876046336⟩, 19,
    [⟨⟨3416035636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13664142667, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5124053458, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r3478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16415485714 92876046336 :=
  path (face J) hinv route13r3478 (by decide +kernel)

/-- Row (2,13), `t = 3745 + 19683z`: buyer `17675349778 + 92876046336z`. -/
def route13r3745 : Chain :=
  ⟨⟨17675349778, 92876046336⟩, 19,
    [⟨⟨9310472308, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨14712845131, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r3745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17675349778 92876046336 :=
  path (face J) hinv route13r3745 (by decide +kernel)

/-- Row (2,13), `t = 3805 + 19683z`: buyer `17958465298 + 92876046336z`. -/
def route13r3805 : Chain :=
  ⟨⟨17958465298, 92876046336⟩, 19,
    [⟨⟨14948508619, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15588946, 80621568⟩, false, 12, 12⟩,
     ⟨⟨591225202, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨16817072212, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r3805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17958465298 92876046336 :=
  path (face J) hinv route13r3805 (by decide +kernel)

/-- Row (2,13), `t = 3807 + 19683z`: buyer `17967902482 + 92876046336z`. -/
def route13r3807 : Chain :=
  ⟨⟨17967902482, 92876046336⟩, 19,
    [⟨⟨7478182036, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6309716212, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2366143435, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨17546779, 90699264⟩, true, 9, 9⟩,
     ⟨⟨3992867218, 20639121408⟩, false, 20, 20⟩], 19⟩

theorem row13r3807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17967902482 92876046336 :=
  path (face J) hinv route13r3807 (by decide +kernel)

/-- Row (2,13), `t = 3836 + 19683z`: buyer `18104741650 + 92876046336z`. -/
def route13r3836 : Chain :=
  ⟨⟨18104741650, 92876046336⟩, 19,
    [⟨⟨11302701076, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2825675227, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨15070268107, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r3836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18104741650 92876046336 :=
  path (face J) hinv route13r3836 (by decide +kernel)

/-- Row (2,13), `t = 3927 + 19683z`: buyer `18534133522 + 92876046336z`. -/
def route13r3927 : Chain :=
  ⟨⟨18534133522, 92876046336⟩, 19,
    [⟨⟨2169519058, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨15427691083, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r3927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18534133522 92876046336 :=
  path (face J) hinv route13r3927 (by decide +kernel)

/-- Row (2,13), `t = 3935 + 19683z`: buyer `18571882258 + 92876046336z`. -/
def route13r3935 : Chain :=
  ⟨⟨18571882258, 92876046336⟩, 19,
    [⟨⟨3864778219, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r3935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18571882258 92876046336 :=
  path (face J) hinv route13r3935 (by decide +kernel)

/-- Row (2,13), `t = 4117 + 19683z`: buyer `19430666002 + 92876046336z`. -/
def route13r4117 : Chain :=
  ⟨⟨19430666002, 92876046336⟩, 19,
    [⟨⟨4043489707, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6823388980, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4548925972, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨16173958834, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19430666002 92876046336 :=
  path (face J) hinv route13r4117 (by decide +kernel)

/-- Row (2,13), `t = 4142 + 19683z`: buyer `19548630802 + 92876046336z`. -/
def route13r4142 : Chain :=
  ⟨⟨19548630802, 92876046336⟩, 19,
    [⟨⟨6102056980, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨12204114139, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13729628395, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨8136075979, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r4142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19548630802 92876046336 :=
  path (face J) hinv route13r4142 (by decide +kernel)

/-- Row (2,13), `t = 4162 + 19683z`: buyer `19643002642 + 92876046336z`. -/
def route13r4162 : Chain :=
  ⟨⟨19643002642, 92876046336⟩, 19,
    [⟨⟨16350706459, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r4162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19643002642 92876046336 :=
  path (face J) hinv route13r4162 (by decide +kernel)

/-- Row (2,13), `t = 4206 + 19683z`: buyer `19850620690 + 92876046336z`. -/
def route13r4206 : Chain :=
  ⟨⟨19850620690, 92876046336⟩, 19,
    [⟨⟨16748961202, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨4130881588, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨61267348, 286654464⟩, false, 17, 17⟩,
     ⟨⟨18588967156, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r4206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19850620690 92876046336 :=
  path (face J) hinv route13r4206 (by decide +kernel)

/-- Row (2,13), `t = 4324 + 19683z`: buyer `20407414546 + 92876046336z`. -/
def route13r4324 : Chain :=
  ⟨⟨20407414546, 92876046336⟩, 19,
    [⟨⟨17218756018, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨1194398290, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨8493498955, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r4324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20407414546 92876046336 :=
  path (face J) hinv route13r4324 (by decide +kernel)

/-- Row (2,13), `t = 4336 + 19683z`: buyer `20464037650 + 92876046336z`. -/
def route13r4336 : Chain :=
  ⟨⟨20464037650, 92876046336⟩, 19,
    [⟨⟨2129266324, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17034130612, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20464037650 92876046336 :=
  path (face J) hinv route13r4336 (by decide +kernel)

/-- Row (2,13), `t = 4397 + 19683z`: buyer `20751871762 + 92876046336z`. -/
def route13r4397 : Chain :=
  ⟨⟨20751871762, 92876046336⟩, 19,
    [⟨⟨17273721835, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r4397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20751871762 92876046336 :=
  path (face J) hinv route13r4397 (by decide +kernel)

/-- Row (2,13), `t = 4435 + 19683z`: buyer `20931178258 + 92876046336z`. -/
def route13r4435 : Chain :=
  ⟨⟨20931178258, 92876046336⟩, 19,
    [⟨⟨17422975387, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20931178258 92876046336 :=
  path (face J) hinv route13r4435 (by decide +kernel)

/-- Row (2,13), `t = 4526 + 19683z`: buyer `21360570130 + 92876046336z`. -/
def route13r4526 : Chain :=
  ⟨⟨21360570130, 92876046336⟩, 19,
    [⟨⟨17780398363, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21360570130 92876046336 :=
  path (face J) hinv route13r4526 (by decide +kernel)

/-- Row (2,13), `t = 4570 + 19683z`: buyer `21568188178 + 92876046336z`. -/
def route13r4570 : Chain :=
  ⟨⟨21568188178, 92876046336⟩, 19,
    [⟨⟨17953218226, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨20197370548, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r4570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21568188178 92876046336 :=
  path (face J) hinv route13r4570 (by decide +kernel)

/-- Row (2,13), `t = 4852 + 19683z`: buyer `22898831122 + 92876046336z`. -/
def route13r4852 : Chain :=
  ⟨⟨22898831122, 92876046336⟩, 19,
    [⟨⟨12061935730, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨19060836715, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22898831122 92876046336 :=
  path (face J) hinv route13r4852 (by decide +kernel)

/-- Row (2,13), `t = 4943 + 19683z`: buyer `23328222994 + 92876046336z`. -/
def route13r4943 : Chain :=
  ⟨⟨23328222994, 92876046336⟩, 19,
    [⟨⟨19418259691, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r4943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23328222994 92876046336 :=
  path (face J) hinv route13r4943 (by decide +kernel)

/-- Row (2,13), `t = 4960 + 19683z`: buyer `23408439058 + 92876046336z`. -/
def route13r4960 : Chain :=
  ⟨⟨23408439058, 92876046336⟩, 19,
    [⟨⟨4623889195, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2055061810, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9875435284, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨9742515508, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r4960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23408439058 92876046336 :=
  path (face J) hinv route13r4960 (by decide +kernel)

/-- Row (2,13), `t = 4967 + 19683z`: buyer `23441469202 + 92876046336z`. -/
def route13r4967 : Chain :=
  ⟨⟨23441469202, 92876046336⟩, 19,
    [⟨⟨6173884891, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2439065620, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4878131275, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5487897682, 21743271936⟩, false, 28, 28⟩], 19⟩

theorem row13r4967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23441469202 92876046336 :=
  path (face J) hinv route13r4967 (by decide +kernel)

/-- Row (2,13), `t = 5051 + 19683z`: buyer `23837830930 + 92876046336z`. -/
def route13r5051 : Chain :=
  ⟨⟨23837830930, 92876046336⟩, 19,
    [⟨⟨9921226987, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9417414772, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨9921226996, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r5051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23837830930 92876046336 :=
  path (face J) hinv route13r5051 (by decide +kernel)

/-- Row (2,13), `t = 5058 + 19683z`: buyer `23870861074 + 92876046336z`. -/
def route13r5058 : Chain :=
  ⟨⟨23870861074, 92876046336⟩, 19,
    [⟨⟨663079474, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨9934974100, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨36837748, 143327232⟩, false, 16, 16⟩,
     ⟨⟨155233963, 603979776⟩, false, 26, 26⟩,
     ⟨⟨5304635794, 20639121408⟩, false, 20, 20⟩], 19⟩

theorem row13r5058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23870861074 92876046336 :=
  path (face J) hinv route13r5058 (by decide +kernel)

/-- Row (2,13), `t = 5142 + 19683z`: buyer `24267222802 + 92876046336z`. -/
def route13r5142 : Chain :=
  ⟨⟨24267222802, 92876046336⟩, 19,
    [⟨⟨3195683659, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1262492308, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨10099938484, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r5142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24267222802 92876046336 :=
  path (face J) hinv route13r5142 (by decide +kernel)

/-- Row (2,13), `t = 5159 + 19683z`: buyer `24347438866 + 92876046336z`. -/
def route13r5159 : Chain :=
  ⟨⟨24347438866, 92876046336⟩, 19,
    [⟨⟨6412494187, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2533331035, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2404685323, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨10133324146, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r5159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24347438866 92876046336 :=
  path (face J) hinv route13r5159 (by decide +kernel)

/-- Row (2,13), `t = 5246 + 19683z`: buyer `24757956370 + 92876046336z`. -/
def route13r5246 : Chain :=
  ⟨⟨24757956370, 92876046336⟩, 19,
    [⟨⟨2576045044, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨20608360372, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r5246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24757956370 92876046336 :=
  path (face J) hinv route13r5246 (by decide +kernel)

/-- Row (2,13), `t = 5249 + 19683z`: buyer `24772112146 + 92876046336z`. -/
def route13r5249 : Chain :=
  ⟨⟨24772112146, 92876046336⟩, 19,
    [⟨⟨11598830740, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10310071771, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r5249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24772112146 92876046336 :=
  path (face J) hinv route13r5249 (by decide +kernel)

/-- Row (2,13), `t = 5341 + 19683z`: buyer `25206222610 + 92876046336z`. -/
def route13r5341 : Chain :=
  ⟨⟨25206222610, 92876046336⟩, 19,
    [⟨⟨2622686779, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10490747122, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r5341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25206222610 92876046336 :=
  path (face J) hinv route13r5341 (by decide +kernel)

/-- Row (2,13), `t = 5431 + 19683z`: buyer `25630895890 + 92876046336z`. -/
def route13r5431 : Chain :=
  ⟨⟨25630895890, 92876046336⟩, 19,
    [⟨⟨2531446507, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨10667494747, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r5431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25630895890 92876046336 :=
  path (face J) hinv route13r5431 (by decide +kernel)

/-- Row (2,13), `t = 5458 + 19683z`: buyer `25758297874 + 92876046336z`. -/
def route13r5458 : Chain :=
  ⟨⟨25758297874, 92876046336⟩, 19,
    [⟨⟨8040389266, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨21441038068, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8040389275, 28991029248⟩, true, 30, 30⟩], 19⟩

theorem row13r5458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25758297874 92876046336 :=
  path (face J) hinv route13r5458 (by decide +kernel)

/-- Row (2,13), `t = 5504 + 19683z`: buyer `25975353106 + 92876046336z`. -/
def route13r5504 : Chain :=
  ⟨⟨25975353106, 92876046336⟩, 19,
    [⟨⟨6841245259, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨21621713428, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3420622612, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨21621713419, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r5504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25975353106 92876046336 :=
  path (face J) hinv route13r5504 (by decide +kernel)

/-- Row (2,13), `t = 5522 + 19683z`: buyer `26060287762 + 92876046336z`. -/
def route13r5522 : Chain :=
  ⟨⟨26060287762, 92876046336⟩, 19,
    [⟨⟨10846206235, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r5522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26060287762 92876046336 :=
  path (face J) hinv route13r5522 (by decide +kernel)

/-- Row (2,13), `t = 5656 + 19683z`: buyer `26692579090 + 92876046336z`. -/
def route13r5656 : Chain :=
  ⟨⟨26692579090, 92876046336⟩, 19,
    [⟨⟨9373525714, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5272608178, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨5554681876, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨146461339, 509607936⟩, false, 21, 21⟩,
     ⟨⟨16664045716, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r5656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26692579090 92876046336 :=
  path (face J) hinv route13r5656 (by decide +kernel)

/-- Row (2,13), `t = 6095 + 19683z`: buyer `28764040978 + 92876046336z`. -/
def route13r6095 : Chain :=
  ⟨⟨28764040978, 92876046336⟩, 19,
    [⟨⟨24269659570, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨23942998900, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨473482162, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨8978624587, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r6095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28764040978 92876046336 :=
  path (face J) hinv route13r6095 (by decide +kernel)

/-- Row (2,13), `t = 6110 + 19683z`: buyer `28834819858 + 92876046336z`. -/
def route13r6110 : Chain :=
  ⟨⟨28834819858, 92876046336⟩, 19,
    [⟨⟨24001914763, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2250179506, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨10125807796, 32614907904⟩, false, 27, 27⟩], 19⟩

theorem row13r6110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28834819858 92876046336 :=
  path (face J) hinv route13r6110 (by decide +kernel)

/-- Row (2,13), `t = 6122 + 19683z`: buyer `28891442962 + 92876046336z`. -/
def route13r6122 : Chain :=
  ⟨⟨28891442962, 92876046336⟩, 19,
    [⟨⟨13527589204, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1503065467, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r6122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28891442962 92876046336 :=
  path (face J) hinv route13r6122 (by decide +kernel)

/-- Row (2,13), `t = 6144 + 19683z`: buyer `28995251986 + 92876046336z`. -/
def route13r6144 : Chain :=
  ⟨⟨28995251986, 92876046336⟩, 19,
    [⟨⟨3394048699, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4525398235, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨22909828843, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨3624406516, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨12067728715, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13576194802, 43486543872⟩, false, 29, 29⟩], 19⟩

theorem row13r6144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28995251986 92876046336 :=
  path (face J) hinv route13r6144 (by decide +kernel)

/-- Row (2,13), `t = 6149 + 19683z`: buyer `29018844946 + 92876046336z`. -/
def route13r6149 : Chain :=
  ⟨⟨29018844946, 92876046336⟩, 19,
    [⟨⟨6038774011, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r6149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29018844946 92876046336 :=
  path (face J) hinv route13r6149 (by decide +kernel)

/-- Row (2,13), `t = 6187 + 19683z`: buyer `29198151442 + 92876046336z`. -/
def route13r6187 : Chain :=
  ⟨⟨29198151442, 92876046336⟩, 19,
    [⟨⟨13671196651, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨94938859, 301989888⟩, false, 25, 25⟩,
     ⟨⟨22529458, 71663616⟩, false, 15, 15⟩,
     ⟨⟨3038043700, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r6187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29198151442 92876046336 :=
  path (face J) hinv route13r6187 (by decide +kernel)

/-- Row (2,13), `t = 6234 + 19683z`: buyer `29419925266 + 92876046336z`. -/
def route13r6234 : Chain :=
  ⟨⟨29419925266, 92876046336⟩, 19,
    [⟨⟨2582819227, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨6887517940, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨12244476340, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r6234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29419925266 92876046336 :=
  path (face J) hinv route13r6234 (by decide +kernel)

/-- Row (2,13), `t = 6338 + 19683z`: buyer `29910658834 + 92876046336z`. -/
def route13r6338 : Chain :=
  ⟨⟨29910658834, 92876046336⟩, 19,
    [⟨⟨24897436075, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r6338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29910658834 92876046336 :=
  path (face J) hinv route13r6338 (by decide +kernel)

/-- Row (2,13), `t = 6356 + 19683z`: buyer `29995593490 + 92876046336z`. -/
def route13r6356 : Chain :=
  ⟨⟨29995593490, 92876046336⟩, 19,
    [⟨⟨28089152011, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨12484067563, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r6356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29995593490 92876046336 :=
  path (face J) hinv route13r6356 (by decide +kernel)

/-- Row (2,13), `t = 6376 + 19683z`: buyer `30089965330 + 92876046336z`. -/
def route13r6376 : Chain :=
  ⟨⟨30089965330, 92876046336⟩, 19,
    [⟨⟨25046689627, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r6376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30089965330 92876046336 :=
  path (face J) hinv route13r6376 (by decide +kernel)

/-- Row (2,13), `t = 6422 + 19683z`: buyer `30307020562 + 92876046336z`. -/
def route13r6422 : Chain :=
  ⟨⟨30307020562, 92876046336⟩, 19,
    [⟨⟨21285589195, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨6306841243, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r6422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30307020562 92876046336 :=
  path (face J) hinv route13r6422 (by decide +kernel)

/-- Row (2,13), `t = 6538 + 19683z`: buyer `30854377234 + 92876046336z`. -/
def route13r6538 : Chain :=
  ⟨⟨30854377234, 92876046336⟩, 19,
    [⟨⟨10835007643, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨12841490539, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r6538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30854377234 92876046336 :=
  path (face J) hinv route13r6538 (by decide +kernel)

/-- Row (2,13), `t = 6719 + 19683z`: buyer `31708442386 + 92876046336z`. -/
def route13r6719 : Chain :=
  ⟨⟨31708442386, 92876046336⟩, 19,
    [⟨⟨7423284178, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨824809330, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨13196949652, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r6719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31708442386 92876046336 :=
  path (face J) hinv route13r6719 (by decide +kernel)

/-- Row (2,13), `t = 6754 + 19683z`: buyer `31873593106 + 92876046336z`. -/
def route13r6754 : Chain :=
  ⟨⟨31873593106, 92876046336⟩, 19,
    [⟨⟨26531369650, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6632842411, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6632842420, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r6754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31873593106 92876046336 :=
  path (face J) hinv route13r6754 (by decide +kernel)

/-- Row (2,13), `t = 6757 + 19683z`: buyer `31887748882 + 92876046336z`. -/
def route13r6757 : Chain :=
  ⟨⟨31887748882, 92876046336⟩, 19,
    [⟨⟨6635788210, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6151186, 17915904⟩, false, 13, 13⟩,
     ⟨⟨2799473140, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨29861046964, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r6757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31887748882 92876046336 :=
  path (face J) hinv route13r6757 (by decide +kernel)

/-- Row (2,13), `t = 6817 + 19683z`: buyer `32170864402 + 92876046336z`. -/
def route13r6817 : Chain :=
  ⟨⟨32170864402, 92876046336⟩, 19,
    [⟨⟨6694704082, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨595756747, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨7531542091, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7531542100, 21743271936⟩, false, 28, 28⟩], 19⟩

theorem row13r6817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32170864402 92876046336 :=
  path (face J) hinv route13r6817 (by decide +kernel)

/-- Row (2,13), `t = 6884 + 19683z`: buyer `32487010066 + 92876046336z`. -/
def route13r6884 : Chain :=
  ⟨⟨32487010066, 92876046336⟩, 19,
    [⟨⟨12834374347, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨27041973931, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r6884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32487010066 92876046336 :=
  path (face J) hinv route13r6884 (by decide +kernel)

/-- Row (2,13), `t = 6946 + 19683z`: buyer `32779562770 + 92876046336z`. -/
def route13r6946 : Chain :=
  ⟨⟨32779562770, 92876046336⟩, 19,
    [⟨⟨13642746427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15348089746, 43486543872⟩, false, 29, 29⟩], 19⟩

theorem row13r6946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32779562770 92876046336 :=
  path (face J) hinv route13r6946 (by decide +kernel)

/-- Row (2,13), `t = 6992 + 19683z`: buyer `32996618002 + 92876046336z`. -/
def route13r6992 : Chain :=
  ⟨⟨32996618002, 92876046336⟩, 19,
    [⟨⟨13733084107, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10299813067, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1546716466, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨27466168114, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13733084116, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r6992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32996618002 92876046336 :=
  path (face J) hinv route13r6992 (by decide +kernel)

/-- Row (2,13), `t = 7204 + 19683z`: buyer `33996959506 + 92876046336z`. -/
def route13r7204 : Chain :=
  ⟨⟨33996959506, 92876046336⟩, 19,
    [⟨⟨14149422955, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7554879883, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨31836201643, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨21224134450, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r7204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33996959506 92876046336 :=
  path (face J) hinv route13r7204 (by decide +kernel)

/-- Row (2,13), `t = 7214 + 19683z`: buyer `34044145426 + 92876046336z`. -/
def route13r7214 : Chain :=
  ⟨⟨34044145426, 92876046336⟩, 19,
    [⟨⟨15940194292, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7084530802, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11955145492, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨33246235, 90699264⟩, true, 9, 9⟩,
     ⟨⟨5977572859, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r7214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34044145426 92876046336 :=
  path (face J) hinv route13r7214 (by decide +kernel)

/-- Row (2,13), `t = 7243 + 19683z`: buyer `34180984594 + 92876046336z`. -/
def route13r7243 : Chain :=
  ⟨⟨34180984594, 92876046336⟩, 19,
    [⟨⟨8002132651, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7113006802, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32008530610, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r7243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34180984594 92876046336 :=
  path (face J) hinv route13r7243 (by decide +kernel)

/-- Row (2,13), `t = 7373 + 19683z`: buyer `34794401554 + 92876046336z`. -/
def route13r7373 : Chain :=
  ⟨⟨34794401554, 92876046336⟩, 19,
    [⟨⟨5430493396, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1357623316, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2290989403, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨14481315730, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r7373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34794401554 92876046336 :=
  path (face J) hinv route13r7373 (by decide +kernel)

/-- Row (2,13), `t = 7445 + 19683z`: buyer `35134140178 + 92876046336z`. -/
def route13r7445 : Chain :=
  ⟨⟨35134140178, 92876046336⟩, 19,
    [⟨⟨24675829588, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨29245427659, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r7445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35134140178 92876046336 :=
  path (face J) hinv route13r7445 (by decide +kernel)

/-- Row (2,13), `t = 7477 + 19683z`: buyer `35285135122 + 92876046336z`. -/
def route13r7477 : Chain :=
  ⟨⟨35285135122, 92876046336⟩, 19,
    [⟨⟨14685557419, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨22028336146, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r7477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35285135122 92876046336 :=
  path (face J) hinv route13r7477 (by decide +kernel)

/-- Row (2,13), `t = 7627 + 19683z`: buyer `35992923922 + 92876046336z`. -/
def route13r7627 : Chain :=
  ⟨⟨35992923922, 92876046336⟩, 19,
    [⟨⟨18959235643, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨29960273611, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r7627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35992923922 92876046336 :=
  path (face J) hinv route13r7627 (by decide +kernel)

/-- Row (2,13), `t = 7687 + 19683z`: buyer `36276039442 + 92876046336z`. -/
def route13r7687 : Chain :=
  ⟨⟨36276039442, 92876046336⟩, 19,
    [⟨⟨30195937108, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10496539, 26873856⟩, false, 12, 12⟩,
     ⟨⟨9554183227, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r7687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36276039442 92876046336 :=
  path (face J) hinv route13r7687 (by decide +kernel)

/-- Row (2,13), `t = 7718 + 19683z`: buyer `36422315794 + 92876046336z`. -/
def route13r7718 : Chain :=
  ⟨⟨36422315794, 92876046336⟩, 19,
    [⟨⟨22738272436, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨30317696587, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r7718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36422315794 92876046336 :=
  path (face J) hinv route13r7718 (by decide +kernel)

/-- Row (2,13), `t = 7862 + 19683z`: buyer `37101793042 + 92876046336z`. -/
def route13r7862 : Chain :=
  ⟨⟨37101793042, 92876046336⟩, 19,
    [⟨⟨30883288987, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r7862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37101793042 92876046336 :=
  path (face J) hinv route13r7862 (by decide +kernel)

/-- Row (2,13), `t = 7930 + 19683z`: buyer `37422657298 + 92876046336z`. -/
def route13r7930 : Chain :=
  ⟨⟨37422657298, 92876046336⟩, 19,
    [⟨⟨31150374292, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2190260692, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨9856173115, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r7930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37422657298 92876046336 :=
  path (face J) hinv route13r7930 (by decide +kernel)

/-- Row (2,13), `t = 7969 + 19683z`: buyer `37606682386 + 92876046336z`. -/
def route13r7969 : Chain :=
  ⟨⟨37606682386, 92876046336⟩, 19,
    [⟨⟨2476160155, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨6603093748, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7825888891, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r7969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37606682386 92876046336 :=
  path (face J) hinv route13r7969 (by decide +kernel)

/-- Row (2,13), `t = 8044 + 19683z`: buyer `37960576786 + 92876046336z`. -/
def route13r8044 : Chain :=
  ⟨⟨37960576786, 92876046336⟩, 19,
    [⟨⟨17773950898, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8886975346, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨31598134939, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r8044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37960576786 92876046336 :=
  path (face J) hinv route13r8044 (by decide +kernel)

/-- Row (2,13), `t = 8317 + 19683z`: buyer `39248752402 + 92876046336z`. -/
def route13r8317 : Chain :=
  ⟨⟨39248752402, 92876046336⟩, 19,
    [⟨⟨32670403867, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39248752402 92876046336 :=
  path (face J) hinv route13r8317 (by decide +kernel)

/-- Row (2,13), `t = 8408 + 19683z`: buyer `39678144274 + 92876046336z`. -/
def route13r8408 : Chain :=
  ⟨⟨39678144274, 92876046336⟩, 19,
    [⟨⟨33027826843, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39678144274 92876046336 :=
  path (face J) hinv route13r8408 (by decide +kernel)

/-- Row (2,13), `t = 8435 + 19683z`: buyer `39805546258 + 92876046336z`. -/
def route13r8435 : Chain :=
  ⟨⟨39805546258, 92876046336⟩, 19,
    [⟨⟨37275609844, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨4141734427, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r8435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39805546258 92876046336 :=
  path (face J) hinv route13r8435 (by decide +kernel)

/-- Row (2,13), `t = 8552 + 19683z`: buyer `40357621522 + 92876046336z`. -/
def route13r8552 : Chain :=
  ⟨⟨40357621522, 92876046336⟩, 19,
    [⟨⟨33593419243, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r8552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40357621522 92876046336 :=
  path (face J) hinv route13r8552 (by decide +kernel)

/-- Row (2,13), `t = 8582 + 19683z`: buyer `40499179282 + 92876046336z`. -/
def route13r8582 : Chain :=
  ⟨⟨40499179282, 92876046336⟩, 19,
    [⟨⟨14221934011, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨395053714, 905969664⟩, true, 25, 25⟩,
     ⟨⟨33711250996, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40499179282 92876046336 :=
  path (face J) hinv route13r8582 (by decide +kernel)

/-- Row (2,13), `t = 8617 + 19683z`: buyer `40664330002 + 92876046336z`. -/
def route13r8617 : Chain :=
  ⟨⟨40664330002, 92876046336⟩, 19,
    [⟨⟨34310528434, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨38079811531, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨14279929300, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨12693270484, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4231090171, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r8617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40664330002 92876046336 :=
  path (face J) hinv route13r8617 (by decide +kernel)

/-- Row (2,13), `t = 8690 + 19683z`: buyer `41008787218 + 92876046336z`. -/
def route13r8690 : Chain :=
  ⟨⟨41008787218, 92876046336⟩, 19,
    [⟨⟨12150751762, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨17067722635, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨126570331, 286654464⟩, true, 17, 17⟩,
     ⟨⟨7200445492, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r8690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41008787218 92876046336 :=
  path (face J) hinv route13r8690 (by decide +kernel)

/-- Row (2,13), `t = 8734 + 19683z`: buyer `41216405266 + 92876046336z`. -/
def route13r8734 : Chain :=
  ⟨⟨41216405266, 92876046336⟩, 19,
    [⟨⟨34308265195, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41216405266 92876046336 :=
  path (face J) hinv route13r8734 (by decide +kernel)

/-- Row (2,13), `t = 8767 + 19683z`: buyer `41372118802 + 92876046336z`. -/
def route13r8767 : Chain :=
  ⟨⟨41372118802, 92876046336⟩, 19,
    [⟨⟨8172270379, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨17218940059, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r8767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41372118802 92876046336 :=
  path (face J) hinv route13r8767 (by decide +kernel)

/-- Row (2,13), `t = 8840 + 19683z`: buyer `41716576018 + 92876046336z`. -/
def route13r8840 : Chain :=
  ⟨⟨41716576018, 92876046336⟩, 19,
    [⟨⟨21974163499, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨542571922, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨34724604043, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r8840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41716576018 92876046336 :=
  path (face J) hinv route13r8840 (by decide +kernel)

/-- Row (2,13), `t = 8842 + 19683z`: buyer `41726013202 + 92876046336z`. -/
def route13r8842 : Chain :=
  ⟨⟨41726013202, 92876046336⟩, 19,
    [⟨⟨21979134523, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9768504178, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨19537008427, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1955906866, 4353564672⟩, true, 13, 13⟩,
     ⟨⟨772703947, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨17366229748, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r8842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41726013202 92876046336 :=
  path (face J) hinv route13r8842 (by decide +kernel)

/-- Row (2,13), `t = 8858 + 19683z`: buyer `41801510674 + 92876046336z`. -/
def route13r8858 : Chain :=
  ⟨⟨41801510674, 92876046336⟩, 19,
    [⟨⟨35270024626, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨5504725684, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨57340891, 127401984⟩, false, 19, 19⟩,
     ⟨⟨17397651547, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r8858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41801510674 92876046336 :=
  path (face J) hinv route13r8858 (by decide +kernel)

/-- Row (2,13), `t = 8870 + 19683z`: buyer `41858133778 + 92876046336z`. -/
def route13r8870 : Chain :=
  ⟨⟨41858133778, 92876046336⟩, 19,
    [⟨⟨24804820018, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨40877083, 90699264⟩, false, 9, 9⟩,
     ⟨⟨4899717460, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨34842435796, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41858133778 92876046336 :=
  path (face J) hinv route13r8870 (by decide +kernel)

/-- Row (2,13), `t = 8916 + 19683z`: buyer `42075189010 + 92876046336z`. -/
def route13r8916 : Chain :=
  ⟨⟨42075189010, 92876046336⟩, 19,
    [⟨⟨35023111147, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r8916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42075189010 92876046336 :=
  path (face J) hinv route13r8916 (by decide +kernel)

/-- Row (2,13), `t = 8949 + 19683z`: buyer `42230902546 + 92876046336z`. -/
def route13r8949 : Chain :=
  ⟨⟨42230902546, 92876046336⟩, 19,
    [⟨⟨37538580043, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨17576363035, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r8949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42230902546 92876046336 :=
  path (face J) hinv route13r8949 (by decide +kernel)

/-- Row (2,13), `t = 9052 + 19683z`: buyer `42716917522 + 92876046336z`. -/
def route13r9052 : Chain :=
  ⟨⟨42716917522, 92876046336⟩, 19,
    [⟨⟨22501092340, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨17778640852, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨35557281748, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r9052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42716917522 92876046336 :=
  path (face J) hinv route13r9052 (by decide +kernel)

/-- Row (2,13), `t = 9145 + 19683z`: buyer `43155746578 + 92876046336z`. -/
def route13r9145 : Chain :=
  ⟨⟨43155746578, 92876046336⟩, 19,
    [⟨⟨17961280084, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8980640011, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11366122555, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r9145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43155746578 92876046336 :=
  path (face J) hinv route13r9145 (by decide +kernel)

/-- Row (2,13), `t = 9146 + 19683z`: buyer `43160465170 + 92876046336z`. -/
def route13r9146 : Chain :=
  ⟨⟨43160465170, 92876046336⟩, 19,
    [⟨⟨17963243947, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r9146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43160465170 92876046336 :=
  path (face J) hinv route13r9146 (by decide +kernel)

/-- Row (2,13), `t = 9310 + 19683z`: buyer `43934314258 + 92876046336z`. -/
def route13r9310 : Chain :=
  ⟨⟨43934314258, 92876046336⟩, 19,
    [⟨⟨1285686379, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5142745522, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨36570634804, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r9310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43934314258 92876046336 :=
  path (face J) hinv route13r9310 (by decide +kernel)

/-- Row (2,13), `t = 9388 + 19683z`: buyer `44302364434 + 92876046336z`. -/
def route13r9388 : Chain :=
  ⟨⟨44302364434, 92876046336⟩, 19,
    [⟨⟨18438498676, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5834056276, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨11668112443, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r9388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44302364434 92876046336 :=
  path (face J) hinv route13r9388 (by decide +kernel)

/-- Row (2,13), `t = 9689 + 19683z`: buyer `45722660626 + 92876046336z`. -/
def route13r9689 : Chain :=
  ⟨⟨45722660626, 92876046336⟩, 19,
    [⟨⟨38059242571, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2676040498, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨19289247508, 39182082048⟩, true, 13, 13⟩,
     ⟨⟨3568053979, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨42816647899, 86973087744⟩, true, 30, 30⟩], 19⟩

theorem row13r9689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45722660626 92876046336 :=
  path (face J) hinv route13r9689 (by decide +kernel)

/-- Row (2,13), `t = 9803 + 19683z`: buyer `46260580114 + 92876046336z`. -/
def route13r9803 : Chain :=
  ⟨⟨46260580114, 92876046336⟩, 19,
    [⟨⟨38507003227, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r9803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46260580114 92876046336 :=
  path (face J) hinv route13r9803 (by decide +kernel)

/-- Row (2,13), `t = 9874 + 19683z`: buyer `46595600146 + 92876046336z`. -/
def route13r9874 : Chain :=
  ⟨⟨46595600146, 92876046336⟩, 19,
    [⟨⟨19392935851, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12272092219, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r9874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46595600146 92876046336 :=
  path (face J) hinv route13r9874 (by decide +kernel)

/-- Row (2,13), `t = 9977 + 19683z`: buyer `47081615122 + 92876046336z`. -/
def route13r9977 : Chain :=
  ⟨⟨47081615122, 92876046336⟩, 19,
    [⟨⟨27900216370, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨57407851, 113246208⟩, true, 22, 22⟩,
     ⟨⟨6975054100, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨39190427380, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r9977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47081615122 92876046336 :=
  path (face J) hinv route13r9977 (by decide +kernel)

/-- Row (2,13), `t = 10031 + 19683z`: buyer `47336419090 + 92876046336z`. -/
def route13r10031 : Chain :=
  ⟨⟨47336419090, 92876046336⟩, 19,
    [⟨⟨28051211314, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5540979979, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨7012802836, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨39402524530, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47336419090 92876046336 :=
  path (face J) hinv route13r10031 (by decide +kernel)

/-- Row (2,13), `t = 10076 + 19683z`: buyer `47548755730 + 92876046336z`. -/
def route13r10076 : Chain :=
  ⟨⟨47548755730, 92876046336⟩, 19,
    [⟨⟨44526681172, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1855278379, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨39579272155, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47548755730 92876046336 :=
  path (face J) hinv route13r10076 (by decide +kernel)

/-- Row (2,13), `t = 10213 + 19683z`: buyer `48195202834 + 92876046336z`. -/
def route13r10213 : Chain :=
  ⟨⟨48195202834, 92876046336⟩, 19,
    [⟨⟨10029342619, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨313416955, 603979776⟩, true, 26, 26⟩,
     ⟨⟨40117370482, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48195202834 92876046336 :=
  path (face J) hinv route13r10213 (by decide +kernel)

/-- Row (2,13), `t = 10238 + 19683z`: buyer `48313167634 + 92876046336z`. -/
def route13r10238 : Chain :=
  ⟨⟨48313167634, 92876046336⟩, 19,
    [⟨⟨9543341755, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨20107781803, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r10238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48313167634 92876046336 :=
  path (face J) hinv route13r10238 (by decide +kernel)

/-- Row (2,13), `t = 10253 + 19683z`: buyer `48383946514 + 92876046336z`. -/
def route13r10253 : Chain :=
  ⟨⟨48383946514, 92876046336⟩, 19,
    [⟨⟨20137239739, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r10253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48383946514 92876046336 :=
  path (face J) hinv route13r10253 (by decide +kernel)

/-- Row (2,13), `t = 10349 + 19683z`: buyer `48836931346 + 92876046336z`. -/
def route13r10349 : Chain :=
  ⟨⟨48836931346, 92876046336⟩, 19,
    [⟨⟨40651541083, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48836931346 92876046336 :=
  path (face J) hinv route13r10349 (by decide +kernel)

/-- Row (2,13), `t = 10368 + 19683z`: buyer `48926584594 + 92876046336z`. -/
def route13r10368 : Chain :=
  ⟨⟨48926584594, 92876046336⟩, 19,
    [⟨⟨1359071794, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨4077215380, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨6880300948, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨40726167796, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20363084146, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19329021298, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨10872574354, 20639121408⟩, false, 20, 20⟩], 19⟩

theorem row13r10368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48926584594 92876046336 :=
  path (face J) hinv route13r10368 (by decide +kernel)

/-- Row (2,13), `t = 10454 + 19683z`: buyer `49332383506 + 92876046336z`. -/
def route13r10454 : Chain :=
  ⟨⟨49332383506, 92876046336⟩, 19,
    [⟨⟨11549236555, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨43851007819, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨6496445611, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨10265988052, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r10454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49332383506 92876046336 :=
  path (face J) hinv route13r10454 (by decide +kernel)

/-- Row (2,13), `t = 10511 + 19683z`: buyer `49601343250 + 92876046336z`. -/
def route13r10511 : Chain :=
  ⟨⟨49601343250, 92876046336⟩, 19,
    [⟨⟨46448811595, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨23224405780, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨20643915988, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨48438811, 90699264⟩, true, 9, 9⟩,
     ⟨⟨20643916267, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r10511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49601343250 92876046336 :=
  path (face J) hinv route13r10511 (by decide +kernel)

/-- Row (2,13), `t = 10577 + 19683z`: buyer `49912770322 + 92876046336z`. -/
def route13r10577 : Chain :=
  ⟨⟨49912770322, 92876046336⟩, 19,
    [⟨⟨10386765595, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r10577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49912770322 92876046336 :=
  path (face J) hinv route13r10577 (by decide +kernel)

/-- Row (2,13), `t = 10675 + 19683z`: buyer `50375192338 + 92876046336z`. -/
def route13r10675 : Chain :=
  ⟨⟨50375192338, 92876046336⟩, 19,
    [⟨⟨5241497428, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13267541170, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨15724492210, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨41931979435, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50375192338 92876046336 :=
  path (face J) hinv route13r10675 (by decide +kernel)

/-- Row (2,13), `t = 10766 + 19683z`: buyer `50804584210 + 92876046336z`. -/
def route13r10766 : Chain :=
  ⟨⟨50804584210, 92876046336⟩, 19,
    [⟨⟨17840841643, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨42289402420, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨42289402411, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50804584210 92876046336 :=
  path (face J) hinv route13r10766 (by decide +kernel)

/-- Row (2,13), `t = 10783 + 19683z`: buyer `50884800274 + 92876046336z`. -/
def route13r10783 : Chain :=
  ⟨⟨50884800274, 92876046336⟩, 19,
    [⟨⟨40205274292, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨15076977931, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2826933364, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨21178086868, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r10783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50884800274 92876046336 :=
  path (face J) hinv route13r10783 (by decide +kernel)

/-- Row (2,13), `t = 10811 + 19683z`: buyer `51016920850 + 92876046336z`. -/
def route13r10811 : Chain :=
  ⟨⟨51016920850, 92876046336⟩, 19,
    [⟨⟨13436555284, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨42466150036, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51016920850 92876046336 :=
  path (face J) hinv route13r10811 (by decide +kernel)

/-- Row (2,13), `t = 10857 + 19683z`: buyer `51233976082 + 92876046336z`. -/
def route13r10857 : Chain :=
  ⟨⟨51233976082, 92876046336⟩, 19,
    [⟨⟨42646825387, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r10857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51233976082 92876046336 :=
  path (face J) hinv route13r10857 (by decide +kernel)

/-- Row (2,13), `t = 10874 + 19683z`: buyer `51314192146 + 92876046336z`. -/
def route13r10874 : Chain :=
  ⟨⟨51314192146, 92876046336⟩, 19,
    [⟨⟨21356798347, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4504949650, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨563118706, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨21356798356, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r10874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51314192146 92876046336 :=
  path (face J) hinv route13r10874 (by decide +kernel)

/-- Row (2,13), `t = 10955 + 19683z`: buyer `51696398098 + 92876046336z`. -/
def route13r10955 : Chain :=
  ⟨⟨51696398098, 92876046336⟩, 19,
    [⟨⟨43618835890, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨43031742427, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8068451707, 14495514624⟩, false, 29, 29⟩], 19⟩

theorem row13r10955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51696398098 92876046336 :=
  path (face J) hinv route13r10955 (by decide +kernel)

/-- Row (2,13), `t = 10965 + 19683z`: buyer `51743584018 + 92876046336z`. -/
def route13r10965 : Chain :=
  ⟨⟨51743584018, 92876046336⟩, 19,
    [⟨⟨45994296907, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨672984667, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨8075816020, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨21535509844, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r10965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51743584018 92876046336 :=
  path (face J) hinv route13r10965 (by decide +kernel)

/-- Row (2,13), `t = 11164 + 19683z`: buyer `52682583826 + 92876046336z`. -/
def route13r11164 : Chain :=
  ⟨⟨52682583826, 92876046336⟩, 19,
    [⟨⟨8222369428, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨21926318482, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r11164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52682583826 92876046336 :=
  path (face J) hinv route13r11164 (by decide +kernel)

/-- Row (2,13), `t = 11320 + 19683z`: buyer `53418684178 + 92876046336z`. -/
def route13r11320 : Chain :=
  ⟨⟨53418684178, 92876046336⟩, 19,
    [⟨⟨694771282, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨247308724, 429981696⟩, false, 16, 16⟩,
     ⟨⟨14069118484, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨25011766162, 43486543872⟩, false, 29, 29⟩], 19⟩

theorem row13r11320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53418684178 92876046336 :=
  path (face J) hinv route13r11320 (by decide +kernel)

/-- Row (2,13), `t = 11345 + 19683z`: buyer `53536648978 + 92876046336z`. -/
def route13r11345 : Chain :=
  ⟨⟨53536648978, 92876046336⟩, 19,
    [⟨⟨45171547570, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨18800249842, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨22281777595, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r11345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53536648978 92876046336 :=
  path (face J) hinv route13r11345 (by decide +kernel)

/-- Row (2,13), `t = 11398 + 19683z`: buyer `53786734354 + 92876046336z`. -/
def route13r11398 : Chain :=
  ⟨⟨53786734354, 92876046336⟩, 19,
    [⟨⟨12592047547, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2798232724, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12592047538, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨11192931154, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r11398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53786734354 92876046336 :=
  path (face J) hinv route13r11398 (by decide +kernel)

/-- Row (2,13), `t = 11437 + 19683z`: buyer `53970759442 + 92876046336z`. -/
def route13r11437 : Chain :=
  ⟨⟨53970759442, 92876046336⟩, 19,
    [⟨⟨25270259563, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6317564923, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨31982672404, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨22462452946, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r11437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53970759442 92876046336 :=
  path (face J) hinv route13r11437 (by decide +kernel)

/-- Row (2,13), `t = 11527 + 19683z`: buyer `54395432722 + 92876046336z`. -/
def route13r11527 : Chain :=
  ⟨⟨54395432722, 92876046336⟩, 19,
    [⟨⟨22639200562, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16979400523, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨32234330674, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨38203650964, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r11527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54395432722 92876046336 :=
  path (face J) hinv route13r11527 (by decide +kernel)

/-- Row (2,13), `t = 11528 + 19683z`: buyer `54400151314 + 92876046336z`. -/
def route13r11528 : Chain :=
  ⟨⟨54400151314, 92876046336⟩, 19,
    [⟨⟨45900127666, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨16118563348, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨22641164434, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12735654994, 21743271936⟩, false, 28, 28⟩], 19⟩

theorem row13r11528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54400151314 92876046336 :=
  path (face J) hinv route13r11528 (by decide +kernel)

/-- Row (2,13), `t = 11619 + 19683z`: buyer `54829543186 + 92876046336z`. -/
def route13r11619 : Chain :=
  ⟨⟨54829543186, 92876046336⟩, 19,
    [⟨⟨1523042866, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨43322108338, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨48737371924, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨34229816020, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2852484427, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12184342930, 20639121408⟩, false, 20, 20⟩], 19⟩

theorem row13r11619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54829543186 92876046336 :=
  path (face J) hinv route13r11619 (by decide +kernel)

/-- Row (2,13), `t = 11684 + 19683z`: buyer `55136251666 + 92876046336z`. -/
def route13r11684 : Chain :=
  ⟨⟨55136251666, 92876046336⟩, 19,
    [⟨⟨17210645236, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5736881746, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r11684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55136251666 92876046336 :=
  path (face J) hinv route13r11684 (by decide +kernel)

/-- Row (2,13), `t = 12017 + 19683z`: buyer `56707542802 + 92876046336z`. -/
def route13r12017 : Chain :=
  ⟨⟨56707542802, 92876046336⟩, 19,
    [⟨⟨47202986395, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r12017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56707542802 92876046336 :=
  path (face J) hinv route13r12017 (by decide +kernel)

/-- Row (2,13), `t = 12061 + 19683z`: buyer `56915160850 + 92876046336z`. -/
def route13r12061 : Chain :=
  ⟨⟨56915160850, 92876046336⟩, 19,
    [⟨⟨48022166962, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨11843951572, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16468507, 26873856⟩, false, 12, 12⟩,
     ⟨⟨14990001211, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r12061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56915160850 92876046336 :=
  path (face J) hinv route13r12061 (by decide +kernel)

/-- Row (2,13), `t = 12100 + 19683z`: buyer `57099185938 + 92876046336z`. -/
def route13r12100 : Chain :=
  ⟨⟨57099185938, 92876046336⟩, 19,
    [⟨⟨3759617179, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨5941123444, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2227921291, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨47528987572, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57099185938 92876046336 :=
  path (face J) hinv route13r12100 (by decide +kernel)

/-- Row (2,13), `t = 12108 + 19683z`: buyer `57136934674 + 92876046336z`. -/
def route13r12108 : Chain :=
  ⟨⟨57136934674, 92876046336⟩, 19,
    [⟨⟨50788386379, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨47560409371, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r12108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57136934674 92876046336 :=
  path (face J) hinv route13r12108 (by decide +kernel)

/-- Row (2,13), `t = 12154 + 19683z`: buyer `57353989906 + 92876046336z`. -/
def route13r12154 : Chain :=
  ⟨⟨57353989906, 92876046336⟩, 19,
    [⟨⟨1258798132, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨23870542420, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨47741084722, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57353989906 92876046336 :=
  path (face J) hinv route13r12154 (by decide +kernel)

/-- Row (2,13), `t = 12191 + 19683z`: buyer `57528577810 + 92876046336z`. -/
def route13r12191 : Chain :=
  ⟨⟨57528577810, 92876046336⟩, 19,
    [⟨⟨34091009074, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨22194667, 35831808⟩, true, 14, 14⟩,
     ⟨⟨47886410548, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57528577810 92876046336 :=
  path (face J) hinv route13r12191 (by decide +kernel)

/-- Row (2,13), `t = 12199 + 19683z`: buyer `57566326546 + 92876046336z`. -/
def route13r12199 : Chain :=
  ⟨⟨57566326546, 92876046336⟩, 19,
    [⟨⟨30323003284, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨11371126258, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨23958916084, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨47917832347, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57566326546 92876046336 :=
  path (face J) hinv route13r12199 (by decide +kernel)

/-- Row (2,13), `t = 12217 + 19683z`: buyer `57651261202 + 92876046336z`. -/
def route13r12217 : Chain :=
  ⟨⟨57651261202, 92876046336⟩, 19,
    [⟨⟨20245161682, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨11997132850, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨35991398548, 57982058496⟩, false, 31, 31⟩], 19⟩

theorem row13r12217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57651261202 92876046336 :=
  path (face J) hinv route13r12217 (by decide +kernel)

/-- Row (2,13), `t = 12335 + 19683z`: buyer `58208055058 + 92876046336z`. -/
def route13r12335 : Chain :=
  ⟨⟨58208055058, 92876046336⟩, 19,
    [⟨⟨48452002930, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨51740493364, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨179654491, 286654464⟩, true, 17, 17⟩,
     ⟨⟨10220344372, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r12335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58208055058 92876046336 :=
  path (face J) hinv route13r12335 (by decide +kernel)

/-- Row (2,13), `t = 12381 + 19683z`: buyer `58425110290 + 92876046336z`. -/
def route13r12381 : Chain :=
  ⟨⟨58425110290, 92876046336⟩, 19,
    [⟨⟨48632678299, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58425110290 92876046336 :=
  path (face J) hinv route13r12381 (by decide +kernel)

/-- Row (2,13), `t = 12707 + 19683z`: buyer `59963371282 + 92876046336z`. -/
def route13r12707 : Chain :=
  ⟨⟨59963371282, 92876046336⟩, 19,
    [⟨⟨49913116651, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59963371282 92876046336 :=
  path (face J) hinv route13r12707 (by decide +kernel)

/-- Row (2,13), `t = 12815 + 19683z`: buyer `60472979218 + 92876046336z`. -/
def route13r12815 : Chain :=
  ⟨⟨60472979218, 92876046336⟩, 19,
    [⟨⟨25168655467, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨56629474804, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨373289995, 573308928⟩, true, 18, 18⟩,
     ⟨⟨995439988, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨25168655476, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r12815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60472979218 92876046336 :=
  path (face J) hinv route13r12815 (by decide +kernel)

/-- Row (2,13), `t = 12934 + 19683z`: buyer `61034491666 + 92876046336z`. -/
def route13r12934 : Chain :=
  ⟨⟨61034491666, 92876046336⟩, 19,
    [⟨⟨51497852338, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨50804710219, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3014048971, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨10716618610, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨50804710228, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r12934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61034491666 92876046336 :=
  path (face J) hinv route13r12934 (by decide +kernel)

/-- Row (2,13), `t = 12954 + 19683z`: buyer `61128863506 + 92876046336z`. -/
def route13r12954 : Chain :=
  ⟨⟨61128863506, 92876046336⟩, 19,
    [⟨⟨54336767563, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨12720816235, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3396047986, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨28621836523, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨57243672820, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r12954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61128863506 92876046336 :=
  path (face J) hinv route13r12954 (by decide +kernel)

/-- Row (2,13), `t = 13025 + 19683z`: buyer `61463883538 + 92876046336z`. -/
def route13r13025 : Chain :=
  ⟨⟨61463883538, 92876046336⟩, 19,
    [⟨⟨51860151730, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨16188018706, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1517626747, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨9592899931, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨51162133204, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61463883538 92876046336 :=
  path (face J) hinv route13r13025 (by decide +kernel)

/-- Row (2,13), `t = 13033 + 19683z`: buyer `61501632274 + 92876046336z`. -/
def route13r13033 : Chain :=
  ⟨⟨61501632274, 92876046336⟩, 19,
    [⟨⟨12798388747, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13667029426, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨759279403, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨16197960763, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r13033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61501632274 92876046336 :=
  path (face J) hinv route13r13033 (by decide +kernel)

/-- Row (2,13), `t = 13088 + 19683z`: buyer `61761154834 + 92876046336z`. -/
def route13r13088 : Chain :=
  ⟨⟨61761154834, 92876046336⟩, 19,
    [⟨⟨14458944340, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨25704789940, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r13088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61761154834 92876046336 :=
  path (face J) hinv route13r13088 (by decide +kernel)

/-- Row (2,13), `t = 13105 + 19683z`: buyer `61841370898 + 92876046336z`. -/
def route13r13105 : Chain :=
  ⟨⟨61841370898, 92876046336⟩, 19,
    [⟨⟨6434543899, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨21716585362, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2714573170, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨13742526898, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨25738175602, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r13105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61841370898 92876046336 :=
  path (face J) hinv route13r13105 (by decide +kernel)

/-- Row (2,13), `t = 13116 + 19683z`: buyer `61893275410 + 92876046336z`. -/
def route13r13116 : Chain :=
  ⟨⟨61893275410, 92876046336⟩, 19,
    [⟨⟨55016244811, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨60442651, 90699264⟩, false, 9, 9⟩,
     ⟨⟨14489874964, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨51519556180, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61893275410 92876046336 :=
  path (face J) hinv route13r13116 (by decide +kernel)

/-- Row (2,13), `t = 13268 + 19683z`: buyer `62610501394 + 92876046336z`. -/
def route13r13268 : Chain :=
  ⟨⟨62610501394, 92876046336⟩, 19,
    [⟨⟨52827610546, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨16490008594, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨19543713643, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1030625524, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨52116570379, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62610501394 92876046336 :=
  path (face J) hinv route13r13268 (by decide +kernel)

/-- Row (2,13), `t = 13286 + 19683z`: buyer `62695436050 + 92876046336z`. -/
def route13r13286 : Chain :=
  ⟨⟨62695436050, 92876046336⟩, 19,
    [⟨⟨26093634715, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r13286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62695436050 92876046336 :=
  path (face J) hinv route13r13286 (by decide +kernel)

/-- Row (2,13), `t = 13287 + 19683z`: buyer `62700154642 + 92876046336z`. -/
def route13r13287 : Chain :=
  ⟨⟨62700154642, 92876046336⟩, 19,
    [⟨⟨55733470795, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨13047799060, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1630974907, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨26095598578, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r13287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62700154642 92876046336 :=
  path (face J) hinv route13r13287 (by decide +kernel)

/-- Row (2,13), `t = 13378 + 19683z`: buyer `63129546514 + 92876046336z`. -/
def route13r13378 : Chain :=
  ⟨⟨63129546514, 92876046336⟩, 19,
    [⟨⟨53265554866, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨6568577515, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨615804139, 905969664⟩, false, 25, 25⟩,
     ⟨⟨14779299412, 21743271936⟩, false, 28, 28⟩], 19⟩

theorem row13r13378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63129546514 92876046336 :=
  path (face J) hinv route13r13378 (by decide +kernel)

/-- Row (2,13), `t = 13450 + 19683z`: buyer `63469285138 + 92876046336z`. -/
def route13r13450 : Chain :=
  ⟨⟨63469285138, 92876046336⟩, 19,
    [⟨⟨6268571371, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨25074285490, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨52831416331, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63469285138 92876046336 :=
  path (face J) hinv route13r13450 (by decide +kernel)

/-- Row (2,13), `t = 13468 + 19683z`: buyer `63554219794 + 92876046336z`. -/
def route13r13468 : Chain :=
  ⟨⟨63554219794, 92876046336⟩, 19,
    [⟨⟨26451057691, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r13468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63554219794 92876046336 :=
  path (face J) hinv route13r13468 (by decide +kernel)

/-- Row (2,13), `t = 13480 + 19683z`: buyer `63610842898 + 92876046336z`. -/
def route13r13480 : Chain :=
  ⟨⟨63610842898, 92876046336⟩, 19,
    [⟨⟨59567904091, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11168981938, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨52949248084, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r13480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63610842898 92876046336 :=
  path (face J) hinv route13r13480 (by decide +kernel)

/-- Row (2,13), `t = 13685 + 19683z`: buyer `64578154258 + 92876046336z`. -/
def route13r13685 : Chain :=
  ⟨⟨64578154258, 92876046336⟩, 19,
    [⟨⟨22677650875, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8504119090, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2126029771, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨53754431707, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r13685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64578154258 92876046336 :=
  path (face J) hinv route13r13685 (by decide +kernel)

/-- Row (2,13), `t = 13958 + 19683z`: buyer `65866329874 + 92876046336z`. -/
def route13r13958 : Chain :=
  ⟨⟨65866329874, 92876046336⟩, 19,
    [⟨⟨54826700635, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r13958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65866329874 92876046336 :=
  path (face J) hinv route13r13958 (by decide +kernel)

/-- Row (2,13), `t = 14041 + 19683z`: buyer `66257973010 + 92876046336z`. -/
def route13r14041 : Chain :=
  ⟨⟨66257973010, 92876046336⟩, 19,
    [⟨⟨2908443259, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨20682263188, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨55152701812, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66257973010 92876046336 :=
  path (face J) hinv route13r14041 (by decide +kernel)

/-- Row (2,13), `t = 14095 + 19683z`: buyer `66512776978 + 92876046336z`. -/
def route13r14095 : Chain :=
  ⟨⟨66512776978, 92876046336⟩, 19,
    [⟨⟨13841199739, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨55364798962, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66512776978 92876046336 :=
  path (face J) hinv route13r14095 (by decide +kernel)

/-- Row (2,13), `t = 14132 + 19683z`: buyer `66687364882 + 92876046336z`. -/
def route13r14132 : Chain :=
  ⟨⟨66687364882, 92876046336⟩, 19,
    [⟨⟨56267464114, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨55510124779, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨243940978, 339738624⟩, true, 22, 22⟩,
     ⟨⟨55510124788, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66687364882 92876046336 :=
  path (face J) hinv route13r14132 (by decide +kernel)

/-- Row (2,13), `t = 14186 + 19683z`: buyer `66942168850 + 92876046336z`. -/
def route13r14186 : Chain :=
  ⟨⟨66942168850, 92876046336⟩, 19,
    [⟨⟨35261718571, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨13930555483, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r14186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66942168850 92876046336 :=
  path (face J) hinv route13r14186 (by decide +kernel)

/-- Row (2,13), `t = 14208 + 19683z`: buyer `67045977874 + 92876046336z`. -/
def route13r14208 : Chain :=
  ⟨⟨67045977874, 92876046336⟩, 19,
    [⟨⟨55808631883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨55808631730, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3310912459, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨19865475019, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨55808631892, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67045977874 92876046336 :=
  path (face J) hinv route13r14208 (by decide +kernel)

/-- Row (2,13), `t = 14231 + 19683z`: buyer `67154505490 + 92876046336z`. -/
def route13r14231 : Chain :=
  ⟨⟨67154505490, 92876046336⟩, 19,
    [⟨⟨35373566674, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1746842770, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨55898969563, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67154505490 92876046336 :=
  path (face J) hinv route13r14231 (by decide +kernel)

/-- Row (2,13), `t = 14302 + 19683z`: buyer `67489525522 + 92876046336z`. -/
def route13r14302 : Chain :=
  ⟨⟨67489525522, 92876046336⟩, 19,
    [⟨⟨63200067787, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨28088919019, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r14302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67489525522 92876046336 :=
  path (face J) hinv route13r14302 (by decide +kernel)

/-- Row (2,13), `t = 14322 + 19683z`: buyer `67583897362 + 92876046336z`. -/
def route13r14322 : Chain :=
  ⟨⟨67583897362, 92876046336⟩, 19,
    [⟨⟨56256392539, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67583897362 92876046336 :=
  path (face J) hinv route13r14322 (by decide +kernel)

/-- Row (2,13), `t = 14368 + 19683z`: buyer `67800952594 + 92876046336z`. -/
def route13r14368 : Chain :=
  ⟨⟨67800952594, 92876046336⟩, 19,
    [⟨⟨14109266971, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r14368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67800952594 92876046336 :=
  path (face J) hinv route13r14368 (by decide +kernel)

/-- Row (2,13), `t = 14393 + 19683z`: buyer `67918917394 + 92876046336z`. -/
def route13r14393 : Chain :=
  ⟨⟨67918917394, 92876046336⟩, 19,
    [⟨⟨17888109931, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨28267630507, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r14393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67918917394 92876046336 :=
  path (face J) hinv route13r14393 (by decide +kernel)

/-- Row (2,13), `t = 14483 + 19683z`: buyer `68343590674 + 92876046336z`. -/
def route13r14483 : Chain :=
  ⟨⟨68343590674, 92876046336⟩, 19,
    [⟨⟨57664904626, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨17999958034, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨15999962635, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨28444378132, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r14483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68343590674 92876046336 :=
  path (face J) hinv route13r14483 (by decide +kernel)

/-- Row (2,13), `t = 14504 + 19683z`: buyer `68442681106 + 92876046336z`. -/
def route13r14504 : Chain :=
  ⟨⟨68442681106, 92876046336⟩, 19,
    [⟨⟨56971238491, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨14242809556, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13519541908, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨12017370619, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r14504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68442681106 92876046336 :=
  path (face J) hinv route13r14504 (by decide +kernel)

/-- Row (2,13), `t = 14518 + 19683z`: buyer `68508741394 + 92876046336z`. -/
def route13r14518 : Chain :=
  ⟨⟨68508741394, 92876046336⟩, 19,
    [⟨⟨13532590891, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9021727243, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨28902125332, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨14256556660, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r14518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68508741394 92876046336 :=
  path (face J) hinv route13r14518 (by decide +kernel)

/-- Row (2,13), `t = 14557 + 19683z`: buyer `68692766482 + 92876046336z`. -/
def route13r14557 : Chain :=
  ⟨⟨68692766482, 92876046336⟩, 19,
    [⟨⟨24122562706, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨3015320338, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨57179407915, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68692766482 92876046336 :=
  path (face J) hinv route13r14557 (by decide +kernel)

/-- Row (2,13), `t = 14609 + 19683z`: buyer `68938133266 + 92876046336z`. -/
def route13r14609 : Chain :=
  ⟨⟨68938133266, 92876046336⟩, 19,
    [⟨⟨58166549938, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨64556605810, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨21518868466, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨336232306, 452984832⟩, true, 24, 24⟩,
     ⟨⟨14345912404, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r14609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68938133266 92876046336 :=
  path (face J) hinv route13r14609 (by decide +kernel)

/-- Row (2,13), `t = 14648 + 19683z`: buyer `69122158354 + 92876046336z`. -/
def route13r14648 : Chain :=
  ⟨⟨69122158354, 92876046336⟩, 19,
    [⟨⟨57536830891, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69122158354 92876046336 :=
  path (face J) hinv route13r14648 (by decide +kernel)

/-- Row (2,13), `t = 14665 + 19683z`: buyer `69202374418 + 92876046336z`. -/
def route13r14665 : Chain :=
  ⟨⟨69202374418, 92876046336⟩, 19,
    [⟨⟨6834802411, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4556534923, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨28801801108, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r14665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69202374418 92876046336 :=
  path (face J) hinv route13r14665 (by decide +kernel)

/-- Row (2,13), `t = 14693 + 19683z`: buyer `69334494994 + 92876046336z`. -/
def route13r14693 : Chain :=
  ⟨⟨69334494994, 92876046336⟩, 19,
    [⟨⟨13695702715, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3043489492, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨57713578516, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69334494994 92876046336 :=
  path (face J) hinv route13r14693 (by decide +kernel)

/-- Row (2,13), `t = 14700 + 19683z`: buyer `69367525138 + 92876046336z`. -/
def route13r14700 : Chain :=
  ⟨⟨69367525138, 92876046336⟩, 19,
    [⟨⟨61660022347, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2706612724, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨71365771, 95551488⟩, false, 17, 17⟩,
     ⟨⟨14435268148, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r14700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69367525138 92876046336 :=
  path (face J) hinv route13r14700 (by decide +kernel)

/-- Row (2,13), `t = 14756 + 19683z`: buyer `69631766290 + 92876046336z`. -/
def route13r14756 : Chain :=
  ⟨⟨69631766290, 92876046336⟩, 19,
    [⟨⟨41263268914, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨905641003, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨6113077012, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨28980512596, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r14756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69631766290 92876046336 :=
  path (face J) hinv route13r14756 (by decide +kernel)

/-- Row (2,13), `t = 14966 + 19683z`: buyer `70622670610 + 92876046336z`. -/
def route13r14966 : Chain :=
  ⟨⟨70622670610, 92876046336⟩, 19,
    [⟨⟨37200419083, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨96876091, 127401984⟩, true, 19, 19⟩,
     ⟨⟨58785847444, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r14966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70622670610 92876046336 :=
  path (face J) hinv route13r14966 (by decide +kernel)

/-- Row (2,13), `t = 15090 + 19683z`: buyer `71207776018 + 92876046336z`. -/
def route13r15090 : Chain :=
  ⟨⟨71207776018, 92876046336⟩, 19,
    [⟨⟨29636442667, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨926138827, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨14818221172, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨50011497010, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r15090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71207776018 92876046336 :=
  path (face J) hinv route13r15090 (by decide +kernel)

/-- Row (2,13), `t = 15098 + 19683z`: buyer `71245524754 + 92876046336z`. -/
def route13r15098 : Chain :=
  ⟨⟨71245524754, 92876046336⟩, 19,
    [⟨⟨14073190075, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1389944683, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨66717345556, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨14826076786, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r15098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71245524754 92876046336 :=
  path (face J) hinv route13r15098 (by decide +kernel)

/-- Row (2,13), `t = 15371 + 19683z`: buyer `72533700370 + 92876046336z`. -/
def route13r15371 : Chain :=
  ⟨⟨72533700370, 92876046336⟩, 19,
    [⟨⟨45282432043, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨795980251, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨15094144018, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r15371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72533700370 92876046336 :=
  path (face J) hinv route13r15371 (by decide +kernel)

/-- Row (2,13), `t = 15409 + 19683z`: buyer `72713006866 + 92876046336z`. -/
def route13r15409 : Chain :=
  ⟨⟨72713006866, 92876046336⟩, 19,
    [⟨⟨14363063083, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨30262914811, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r15409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72713006866 92876046336 :=
  path (face J) hinv route13r15409 (by decide +kernel)

/-- Row (2,13), `t = 15482 + 19683z`: buyer `73057464082 + 92876046336z`. -/
def route13r15482 : Chain :=
  ⟨⟨73057464082, 92876046336⟩, 19,
    [⟨⟨61642235314, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨17103530683, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨18264366091, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨30406276891, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25655296114, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨60812553547, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r15482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73057464082 92876046336 :=
  path (face J) hinv route13r15482 (by decide +kernel)

/-- Row (2,13), `t = 15505 + 19683z`: buyer `73165991698 + 92876046336z`. -/
def route13r15505 : Chain :=
  ⟨⟨73165991698, 92876046336⟩, 19,
    [⟨⟨951607675, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨338731444, 429981696⟩, true, 16, 16⟩,
     ⟨⟨11419292107, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨68515752628, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r15505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73165991698 92876046336 :=
  path (face J) hinv route13r15505 (by decide +kernel)

/-- Row (2,13), `t = 15664 + 19683z`: buyer `73916247826 + 92876046336z`. -/
def route13r15664 : Chain :=
  ⟨⟨73916247826, 92876046336⟩, 19,
    [⟨⟨35081344180, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨46145549620, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨61527399499, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r15664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73916247826 92876046336 :=
  path (face J) hinv route13r15664 (by decide +kernel)

/-- Row (2,13), `t = 15733 + 19683z`: buyer `74241830674 + 92876046336z`. -/
def route13r15733 : Chain :=
  ⟨⟨74241830674, 92876046336⟩, 19,
    [⟨⟨14665052971, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨52142410162, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨16498184626, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨15449603131, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r15733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74241830674 92876046336 :=
  path (face J) hinv route13r15733 (by decide +kernel)

/-- Row (2,13), `t = 15817 + 19683z`: buyer `74638192402 + 92876046336z`. -/
def route13r15817 : Chain :=
  ⟨⟨74638192402, 92876046336⟩, 19,
    [⟨⟨31064170699, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨16586264971, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨23298128011, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨34947192052, 43486543872⟩, false, 29, 29⟩], 19⟩

theorem row13r15817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74638192402 92876046336 :=
  path (face J) hinv route13r15817 (by decide +kernel)

/-- Row (2,13), `t = 15854 + 19683z`: buyer `74812780306 + 92876046336z`. -/
def route13r15854 : Chain :=
  ⟨⟨74812780306, 92876046336⟩, 19,
    [⟨⟨29555666290, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15568416811, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨62273667250, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r15854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74812780306 92876046336 :=
  path (face J) hinv route13r15854 (by decide +kernel)

/-- Row (2,13), `t = 15990 + 19683z`: buyer `75454508818 + 92876046336z`. -/
def route13r15990 : Chain :=
  ⟨⟨75454508818, 92876046336⟩, 19,
    [⟨⟨7850979730, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨70658817364, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨70658817355, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨62807837851, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r15990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75454508818 92876046336 :=
  path (face J) hinv route13r15990 (by decide +kernel)

/-- Row (2,13), `t = 16061 + 19683z`: buyer `75789528850 + 92876046336z`. -/
def route13r16061 : Chain :=
  ⟨⟨75789528850, 92876046336⟩, 19,
    [⟨⟨8871568075, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨233918299, 286654464⟩, true, 17, 17⟩,
     ⟨⟨31543353163, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r16061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75789528850 92876046336 :=
  path (face J) hinv route13r16061 (by decide +kernel)

/-- Row (2,13), `t = 16172 + 19683z`: buyer `76313292562 + 92876046336z`. -/
def route13r16172 : Chain :=
  ⟨⟨76313292562, 92876046336⟩, 19,
    [⟨⟨7537115314, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨63522683803, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r16172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76313292562 92876046336 :=
  path (face J) hinv route13r16172 (by decide +kernel)

/-- Row (2,13), `t = 16250 + 19683z`: buyer `76681342738 + 92876046336z`. -/
def route13r16250 : Chain :=
  ⟨⟨76681342738, 92876046336⟩, 19,
    [⟨⟨15957261586, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨71807677147, 86973087744⟩, true, 30, 30⟩], 19⟩

theorem row13r16250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76681342738 92876046336 :=
  path (face J) hinv route13r16250 (by decide +kernel)

/-- Row (2,13), `t = 16816 + 19683z`: buyer `79352065810 + 92876046336z`. -/
def route13r16816 : Chain :=
  ⟨⟨79352065810, 92876046336⟩, 19,
    [⟨⟨74308656043, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨66052138546, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨33476652820, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨66052138708, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r16816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79352065810 92876046336 :=
  path (face J) hinv route13r16816 (by decide +kernel)

/-- Row (2,13), `t = 16895 + 19683z`: buyer `79724834578 + 92876046336z`. -/
def route13r16895 : Chain :=
  ⟨⟨79724834578, 92876046336⟩, 19,
    [⟨⟨33181214491, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r16895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79724834578 92876046336 :=
  path (face J) hinv route13r16895 (by decide +kernel)

/-- Row (2,13), `t = 16927 + 19683z`: buyer `79875829522 + 92876046336z`. -/
def route13r16927 : Chain :=
  ⟨⟨79875829522, 92876046336⟩, 19,
    [⟨⟨8311014523, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨657414235, 764411904⟩, true, 20, 20⟩,
     ⟨⟨74799130708, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r16927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79875829522 92876046336 :=
  path (face J) hinv route13r16927 (by decide +kernel)

/-- Row (2,13), `t = 16929 + 19683z`: buyer `79885266706 + 92876046336z`. -/
def route13r16929 : Chain :=
  ⟨⟨79885266706, 92876046336⟩, 19,
    [⟨⟨2219035186, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨66495971755, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4155998194, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17752281490, 20639121408⟩, false, 20, 20⟩], 19⟩

theorem row13r16929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79885266706 92876046336 :=
  path (face J) hinv route13r16929 (by decide +kernel)

/-- Row (2,13), `t = 16970 + 19683z`: buyer `80078728978 + 92876046336z`. -/
def route13r16970 : Chain :=
  ⟨⟨80078728978, 92876046336⟩, 19,
    [⟨⟨10545347026, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨11863515412, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨33328504180, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r16970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80078728978 92876046336 :=
  path (face J) hinv route13r16970 (by decide +kernel)

/-- Row (2,13), `t = 16987 + 19683z`: buyer `80158945042 + 92876046336z`. -/
def route13r16987 : Chain :=
  ⟨⟨80158945042, 92876046336⟩, 19,
    [⟨⟨14074547275, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨10555910452, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨50042834731, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨33361889842, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r16987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80158945042 92876046336 :=
  path (face J) hinv route13r16987 (by decide +kernel)

/-- Row (2,13), `t = 17078 + 19683z`: buyer `80588336914 + 92876046336z`. -/
def route13r17078 : Chain :=
  ⟨⟨80588336914, 92876046336⟩, 19,
    [⟨⟨47756051506, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2358323506, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨11939012884, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨33540601330, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r17078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80588336914 92876046336 :=
  path (face J) hinv route13r17078 (by decide +kernel)

/-- Row (2,13), `t = 17164 + 19683z`: buyer `80994135826 + 92876046336z`. -/
def route13r17164 : Chain :=
  ⟨⟨80994135826, 92876046336⟩, 19,
    [⟨⟨67418986996, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21331788859, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r17164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80994135826 92876046336 :=
  path (face J) hinv route13r17164 (by decide +kernel)

/-- Row (2,13), `t = 17168 + 19683z`: buyer `81013010194 + 92876046336z`. -/
def route13r17168 : Chain :=
  ⟨⟨81013010194, 92876046336⟩, 19,
    [⟨⟨33717348955, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r17168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81013010194 92876046336 :=
  path (face J) hinv route13r17168 (by decide +kernel)

/-- Row (2,13), `t = 17183 + 19683z`: buyer `81083789074 + 92876046336z`. -/
def route13r17183 : Chain :=
  ⟨⟨81083789074, 92876046336⟩, 19,
    [⟨⟨33746806891, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r17183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81083789074 92876046336 :=
  path (face J) hinv route13r17183 (by decide +kernel)

/-- Row (2,13), `t = 17219 + 19683z`: buyer `81253658386 + 92876046336z`. -/
def route13r17219 : Chain :=
  ⟨⟨81253658386, 92876046336⟩, 19,
    [⟨⟨68557774258, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨19022347090, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨79349275, 90699264⟩, false, 9, 9⟩,
     ⟨⟨16908752827, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16908752971, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r17219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81253658386 92876046336 :=
  path (face J) hinv route13r17219 (by decide +kernel)

/-- Row (2,13), `t = 17328 + 19683z`: buyer `81767984914 + 92876046336z`. -/
def route13r17328 : Chain :=
  ⟨⟨81767984914, 92876046336⟩, 19,
    [⟨⟨72682653259, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨18170663284, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨34031566900, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨252370324, 286654464⟩, false, 17, 17⟩,
     ⟨⟨76571025652, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r17328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81767984914 92876046336 :=
  path (face J) hinv route13r17328 (by decide +kernel)

/-- Row (2,13), `t = 17365 + 19683z`: buyer `81942572818 + 92876046336z`. -/
def route13r17365 : Chain :=
  ⟨⟨81942572818, 92876046336⟩, 19,
    [⟨⟨69139045810, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨76734517195, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨799317883, 905969664⟩, false, 25, 25⟩,
     ⟨⟨34104229867, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r17365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81942572818 92876046336 :=
  path (face J) hinv route13r17365 (by decide +kernel)

/-- Row (2,13), `t = 17407 + 19683z`: buyer `82140753682 + 92876046336z`. -/
def route13r17407 : Chain :=
  ⟨⟨82140753682, 92876046336⟩, 19,
    [⟨⟨69306260914, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨68373424180, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10816889428, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨21633778747, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r17407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82140753682 92876046336 :=
  path (face J) hinv route13r17407 (by decide +kernel)

/-- Row (2,13), `t = 17441 + 19683z`: buyer `82301185810 + 92876046336z`. -/
def route13r17441 : Chain :=
  ⟨⟨82301185810, 92876046336⟩, 19,
    [⟨⟨10838016235, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨2408448052, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4281685426, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6422528116, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2408448043, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨34253483419, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r17441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82301185810 92876046336 :=
  path (face J) hinv route13r17441 (by decide +kernel)

/-- Row (2,13), `t = 17624 + 19683z`: buyer `83164688146 + 92876046336z`. -/
def route13r17624 : Chain :=
  ⟨⟨83164688146, 92876046336⟩, 19,
    [⟨⟨70170205618, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨8653217563, 9663676416⟩, true, 30, 30⟩], 19⟩

theorem row13r17624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83164688146 92876046336 :=
  path (face J) hinv route13r17624 (by decide +kernel)

/-- Row (2,13), `t = 17893 + 19683z`: buyer `84433989394 + 92876046336z`. -/
def route13r17893 : Chain :=
  ⟨⟨84433989394, 92876046336⟩, 19,
    [⟨⟨8785287316, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4392643627, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨22237758523, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r17893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84433989394 92876046336 :=
  path (face J) hinv route13r17893 (by decide +kernel)

/-- Row (2,13), `t = 17923 + 19683z`: buyer `84575547154 + 92876046336z`. -/
def route13r17923 : Chain :=
  ⟨⟨84575547154, 92876046336⟩, 19,
    [⟨⟨5568760306, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨70400130292, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r17923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84575547154 92876046336 :=
  path (face J) hinv route13r17923 (by decide +kernel)

/-- Row (2,13), `t = 17931 + 19683z`: buyer `84613295890 + 92876046336z`. -/
def route13r17931 : Chain :=
  ⟨⟨84613295890, 92876046336⟩, 19,
    [⟨⟨75211818571, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨70431552091, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r17931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84613295890 92876046336 :=
  path (face J) hinv route13r17931 (by decide +kernel)

/-- Row (2,13), `t = 17977 + 19683z`: buyer `84830351122 + 92876046336z`. -/
def route13r17977 : Chain :=
  ⟨⟨84830351122, 92876046336⟩, 19,
    [⟨⟨17653056859, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2094576571, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨70612227442, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r17977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84830351122 92876046336 :=
  path (face J) hinv route13r17977 (by decide +kernel)

/-- Row (2,13), `t = 18002 + 19683z`: buyer `84948315922 + 92876046336z`. -/
def route13r18002 : Chain :=
  ⟨⟨84948315922, 92876046336⟩, 19,
    [⟨⟨79549223131, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨349581547, 382205952⟩, true, 19, 19⟩,
     ⟨⟨35355210283, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r18002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84948315922 92876046336 :=
  path (face J) hinv route13r18002 (by decide +kernel)

/-- Row (2,13), `t = 18130 + 19683z`: buyer `85552295698 + 92876046336z`. -/
def route13r18130 : Chain :=
  ⟨⟨85552295698, 92876046336⟩, 19,
    [⟨⟨17803292338, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨80114815540, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r18130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85552295698 92876046336 :=
  path (face J) hinv route13r18130 (by decide +kernel)

/-- Row (2,13), `t = 18180 + 19683z`: buyer `85788225298 + 92876046336z`. -/
def route13r18180 : Chain :=
  ⟨⟨85788225298, 92876046336⟩, 19,
    [⟨⟨2383006258, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨35704777915, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19064050066, 20639121408⟩, false, 20, 20⟩], 19⟩

theorem row13r18180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85788225298 92876046336 :=
  path (face J) hinv route13r18180 (by decide +kernel)

/-- Row (2,13), `t = 18250 + 19683z`: buyer `86118526738 + 92876046336z`. -/
def route13r18250 : Chain :=
  ⟨⟨86118526738, 92876046336⟩, 19,
    [⟨⟨17921124091, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26881685938, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨35842248235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨71684496370, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r18250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86118526738 92876046336 :=
  path (face J) hinv route13r18250 (by decide +kernel)

/-- Row (2,13), `t = 18272 + 19683z`: buyer `86222335762 + 92876046336z`. -/
def route13r18272 : Chain :=
  ⟨⟨86222335762, 92876046336⟩, 19,
    [⟨⟨71770906315, 77309411328⟩, true, 33, 33⟩], 19⟩

theorem row13r18272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86222335762 92876046336 :=
  path (face J) hinv route13r18272 (by decide +kernel)

/-- Row (2,13), `t = 18275 + 19683z`: buyer `86236491538 + 92876046336z`. -/
def route13r18275 : Chain :=
  ⟨⟨86236491538, 92876046336⟩, 19,
    [⟨⟨80755525675, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨35891344747, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r18275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86236491538 92876046336 :=
  path (face J) hinv route13r18275 (by decide +kernel)

/-- Row (2,13), `t = 18287 + 19683z`: buyer `86293114642 + 92876046336z`. -/
def route13r18287 : Chain :=
  ⟨⟨86293114642, 92876046336⟩, 19,
    [⟨⟨71829822196, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17957455282, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨26936183323, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r18287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86293114642 92876046336 :=
  path (face J) hinv route13r18287 (by decide +kernel)

/-- Row (2,13), `t = 18400 + 19683z`: buyer `86826315538 + 92876046336z`. -/
def route13r18400 : Chain :=
  ⟨⟨86826315538, 92876046336⟩, 19,
    [⟨⟨73259703730, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨20326965499, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨13551310324, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨423478450, 452984832⟩, true, 24, 24⟩,
     ⟨⟨5081741524, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨18068413780, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r18400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86826315538 92876046336 :=
  path (face J) hinv route13r18400 (by decide +kernel)

/-- Row (2,13), `t = 18472 + 19683z`: buyer `87166054162 + 92876046336z`. -/
def route13r18472 : Chain :=
  ⟨⟨87166054162, 92876046336⟩, 19,
    [⟨⟨8608993003, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨36278225659, 38654705664⟩, true, 32, 32⟩], 19⟩

theorem row13r18472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87166054162 92876046336 :=
  path (face J) hinv route13r18472 (by decide +kernel)

/-- Row (2,13), `t = 18503 + 19683z`: buyer `87312330514 + 92876046336z`. -/
def route13r18503 : Chain :=
  ⟨⟨87312330514, 92876046336⟩, 19,
    [⟨⟨73669778866, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨36339105394, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20440746802, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨30661120180, 32614907904⟩, false, 27, 27⟩], 19⟩

theorem row13r18503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87312330514 92876046336 :=
  path (face J) hinv route13r18503 (by decide +kernel)

/-- Row (2,13), `t = 18735 + 19683z`: buyer `88407043858 + 92876046336z`. -/
def route13r18735 : Chain :=
  ⟨⟨88407043858, 92876046336⟩, 19,
    [⟨⟨74593443250, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨18397360747, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨62091092530, 65229815808⟩, false, 28, 28⟩], 19⟩

theorem row13r18735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88407043858 92876046336 :=
  path (face J) hinv route13r18735 (by decide +kernel)

/-- Row (2,13), `t = 18757 + 19683z`: buyer `88510852882 + 92876046336z`. -/
def route13r18757 : Chain :=
  ⟨⟨88510852882, 92876046336⟩, 19,
    [⟨⟨41442667282, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4604740786, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨73675852948, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r18757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88510852882 92876046336 :=
  path (face J) hinv route13r18757 (by decide +kernel)

/-- Row (2,13), `t = 18848 + 19683z`: buyer `88940244754 + 92876046336z`. -/
def route13r18848 : Chain :=
  ⟨⟨88940244754, 92876046336⟩, 19,
    [⟨⟨75043331506, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨74033275915, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨74033275924, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r18848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88940244754 92876046336 :=
  path (face J) hinv route13r18848 (by decide +kernel)

/-- Row (2,13), `t = 18896 + 19683z`: buyer `89166737170 + 92876046336z`. -/
def route13r18896 : Chain :=
  ⟨⟨89166737170, 92876046336⟩, 19,
    [⟨⟨37110903355, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9277725835, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨15656162356, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r18896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89166737170 92876046336 :=
  path (face J) hinv route13r18896 (by decide +kernel)

/-- Row (2,13), `t = 18939 + 19683z`: buyer `89369636626 + 92876046336z`. -/
def route13r18939 : Chain :=
  ⟨⟨89369636626, 92876046336⟩, 19,
    [⟨⟨79439677003, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨87275035, 90699264⟩, false, 9, 9⟩,
     ⟨⟨1961473492, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨74390698900, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r18939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89369636626 92876046336 :=
  path (face J) hinv route13r18939 (by decide +kernel)

/-- Row (2,13), `t = 19253 + 19683z`: buyer `90851274514 + 92876046336z`. -/
def route13r19253 : Chain :=
  ⟨⟨90851274514, 92876046336⟩, 19,
    [⟨⟨56718003403, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨8972965387, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨18906001138, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r19253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90851274514 92876046336 :=
  path (face J) hinv route13r19253 (by decide +kernel)

/-- Row (2,13), `t = 19291 + 19683z`: buyer `91030581010 + 92876046336z`. -/
def route13r19291 : Chain :=
  ⟨⟨91030581010, 92876046336⟩, 19,
    [⟨⟨37886629042, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨37886629051, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r19291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91030581010 92876046336 :=
  path (face J) hinv route13r19291 (by decide +kernel)

/-- Row (2,13), `t = 19292 + 19683z`: buyer `91035299602 + 92876046336z`. -/
def route13r19292 : Chain :=
  ⟨⟨91035299602, 92876046336⟩, 19,
    [⟨⟨53946844210, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨9472148146, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13486711060, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨37888592914, 38654705664⟩, false, 32, 32⟩], 19⟩

theorem row13r19292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91035299602 92876046336 :=
  path (face J) hinv route13r19292 (by decide +kernel)

/-- Row (2,13), `t = 19333 + 19683z`: buyer `91228761874 + 92876046336z`. -/
def route13r19333 : Chain :=
  ⟨⟨91228761874, 92876046336⟩, 19,
    [⟨⟨75938222539, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨85430500372, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r19333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91228761874 92876046336 :=
  path (face J) hinv route13r19333 (by decide +kernel)

/-- Row (2,13), `t = 19351 + 19683z`: buyer `91313696530 + 92876046336z`. -/
def route13r19351 : Chain :=
  ⟨⟨91313696530, 92876046336⟩, 19,
    [⟨⟨77045931442, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨38004460795, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨85510036756, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨26421787, 26873856⟩, false, 12, 12⟩,
     ⟨⟨24049697851, 24461180928⟩, false, 25, 25⟩], 19⟩

theorem row13r19351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91313696530 92876046336 :=
  path (face J) hinv route13r19351 (by decide +kernel)

/-- Row (2,13), `t = 19364 + 19683z`: buyer `91375038226 + 92876046336z`. -/
def route13r19364 : Chain :=
  ⟨⟨91375038226, 92876046336⟩, 19,
    [⟨⟨77097688498, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨32087804914, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨76059982027, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r19364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91375038226 92876046336 :=
  path (face J) hinv route13r19364 (by decide +kernel)

/-- Row (2,13), `t = 19370 + 19683z`: buyer `91403349778 + 92876046336z`. -/
def route13r19370 : Chain :=
  ⟨⟨91403349778, 92876046336⟩, 19,
    [⟨⟨77121576370, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨19020887092, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨48146620564, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨28531330642, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r19370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91403349778 92876046336 :=
  path (face J) hinv route13r19370 (by decide +kernel)

/-- Row (2,13), `t = 19515 + 19683z`: buyer `92087545618 + 92876046336z`. -/
def route13r19515 : Chain :=
  ⟨⟨92087545618, 92876046336⟩, 19,
    [⟨⟨76653068491, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨86234702068, 86973087744⟩, false, 30, 30⟩], 19⟩

theorem row13r19515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92087545618 92876046336 :=
  path (face J) hinv route13r19515 (by decide +kernel)

/-- Row (2,13), `t = 19615 + 19683z`: buyer `92559404818 + 92876046336z`. -/
def route13r19615 : Chain :=
  ⟨⟨92559404818, 92876046336⟩, 19,
    [⟨⟨16251857083, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨20568756619, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨4338722098, 4353564672⟩, false, 13, 13⟩,
     ⟨⟨4062964267, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2708642827, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨90390043, 90699264⟩, true, 9, 9⟩,
     ⟨⟨19261460251, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r19615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92559404818 92876046336 :=
  path (face J) hinv route13r19615 (by decide +kernel)

/-- Row (2,13), `t = 19637 + 19683z`: buyer `92663213842 + 92876046336z`. -/
def route13r19637 : Chain :=
  ⟨⟨92663213842, 92876046336⟩, 19,
    [⟨⟨43978830004, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨57849188212, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨77132250955, 77309411328⟩, false, 33, 33⟩], 19⟩

theorem row13r19637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92663213842 92876046336 :=
  path (face J) hinv route13r19637 (by decide +kernel)

end CollatzConjecture.UnifiedTernary19683Row13
