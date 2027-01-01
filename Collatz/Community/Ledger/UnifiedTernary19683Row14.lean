import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-19683 lines on row (2,14): 294 new classes

Formalizes the 294 new exact face-price Bottom-helper paths of
n-887a0a976f on row (2,14) (t = 68, 95, 99, 186, 206, 254, 335, 368, 417, 443, 471, 485, 508, 557, 562, 576, 752, 798, 1088, 1110, 1175, 1179, 1247, 1270, 1313, 1404, 1433, 1487, 1592, 1596, 1632, 1723, 1839, 1922, 2100, 2127, 2195, 2276, 2321, 2358, 2384, 2412, 2426, 2573, 2648, 2726, 2765, 2784, 2946, 2988, 3068, 3110, 3527, 3573, 3624, 3671, 3689, 3762, 3783, 3800, 4026, 4041, 4045, 4068, 4136, 4217, 4325, 4458, 4535, 4549, 4706, 4725, 4746, 4755, 4787, 4796, 4887, 4898, 4970, 4978, 5040, 5057, 5120, 5133, 5175, 5224, 5241, 5315, 5369, 5406, 5459, 5460, 5474, 5484, 5552, 5696, 5707, 5741, 5804, 5876, 5895, 5903, 5982, 6119, 6131, 6213, 6530, 6619, 6621, 6647, 6660, 6839, 6992, 7002, 7083, 7089, 7184, 7193, 7206, 7334, 7347, 7401, 7492, 7506, 7544, 7671, 7673, 7674, 7682, 7982, 7993, 8038, 8090, 8099, 8109, 8132, 8190, 8298, 8363, 8417, 8522, 8523, 8780, 8852, 8943, 9125, 9197, 9212, 9288, 9341, 9342, 9350, 9356, 9379, 9433, 9447, 9494, 9576, 9665, 9955, 9959, 10040, 10148, 10304, 10358, 10503, 10529, 10587, 10620, 10685, 10730, 10763, 10971, 10975, 10998, 11388, 11465, 11479, 11519, 11555, 11564, 11580, 11601, 11646, 11655, 11661, 11900, 11991, 12014, 12025, 12072, 12082, 12105, 12173, 12180, 12245, 12271, 12299, 12404, 12470, 12662, 12753, 12815, 12848, 12912, 12916, 12997, 13007, 13329, 13406, 13460, 13503, 13505, 13733, 13883, 13922, 13923, 14030, 14046, 14057, 14121, 14157, 14232, 14345, 14369, 14502, 14567, 14603, 14606, 14774, 14840, 14879, 14880, 14944, 15084, 15126, 15164, 15293, 15347, 15416, 15490, 15537, 15782, 15818, 15896, 16127, 16136, 16181, 16218, 16244, 16272, 16286, 16352, 16469, 16508, 16553, 16635, 16726, 16730, 16821, 16961, 16980, 17234, 17246, 17288, 17342, 17387, 17393, 17433, 17478, 17549, 17765, 17810, 17837, 17856, 17909, 18122, 18141, 18162, 18449, 18485, 18576, 18606, 18747, 18921, 18980, 19071, 19092, 19146, 19237, 19334, 19335, 19592, 19664 mod 19683), each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
294 whole ternary progressions only (each 1/19683 of its row
parameter, not lifts of the 1255 mod-6561 classes, whose 3765
lifts are excluded; parents 1110, 5040 mod 6561 have all three
lifts paid by separate certificates, no mod-6561 certificate):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary19683Row14
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,14), `t = 68 + 19683z`: buyer `643591954 + 185752092672z`. -/
def route14r68 : Chain :=
  ⟨⟨643591954, 185752092672⟩, 20,
    [⟨⟨381387826, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨784747, 226492416⟩, true, 23, 23⟩,
     ⟨⟨95346964, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨535721716, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r68_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 643591954 185752092672 :=
  path (face J) hinv route14r68 (by decide +kernel)

/-- Row (2,14), `t = 95 + 19683z`: buyer `898395922 + 185752092672z`. -/
def route14r95 : Chain :=
  ⟨⟨898395922, 185752092672⟩, 20,
    [⟨⟨532382770, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨105161995, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨133095700, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨747818866, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r95_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 898395922 185752092672 :=
  path (face J) hinv route14r95 (by decide +kernel)

/-- Row (2,14), `t = 99 + 19683z`: buyer `936144658 + 185752092672z`. -/
def route14r99 : Chain :=
  ⟨⟨936144658, 185752092672⟩, 20,
    [⟨⟨74050507, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨779240683, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨292215259, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨292215250, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r99_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 936144658 185752092672 :=
  path (face J) hinv route14r99 (by decide +kernel)

/-- Row (2,14), `t = 186 + 19683z`: buyer `1757179666 + 185752092672z`. -/
def route14r186 : Chain :=
  ⟨⟨1757179666, 185752092672⟩, 20,
    [⟨⟨365666203, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11427067, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1462664818, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1757179666 185752092672 :=
  path (face J) hinv route14r186 (by decide +kernel)

/-- Row (2,14), `t = 206 + 19683z`: buyer `1945923346 + 185752092672z`. -/
def route14r206 : Chain :=
  ⟨⟨1945923346, 185752092672⟩, 20,
    [⟨⟨809886907, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1945923346 185752092672 :=
  path (face J) hinv route14r206 (by decide +kernel)

/-- Row (2,14), `t = 254 + 19683z`: buyer `2398908178 + 185752092672z`. -/
def route14r254 : Chain :=
  ⟨⟨2398908178, 185752092672⟩, 20,
    [⟨⟨1996835419, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2398908178 185752092672 :=
  path (face J) hinv route14r254 (by decide +kernel)

/-- Row (2,14), `t = 335 + 19683z`: buyer `3163320082 + 185752092672z`. -/
def route14r335 : Chain :=
  ⟨⟨3163320082, 185752092672⟩, 20,
    [⟨⟨2962267723, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1481133844, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1316563156, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3089179, 181398528⟩, true, 10, 10⟩,
     ⟨⟨1316563435, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3163320082 185752092672 :=
  path (face J) hinv route14r335 (by decide +kernel)

/-- Row (2,14), `t = 368 + 19683z`: buyer `3474747154 + 185752092672z`. -/
def route14r368 : Chain :=
  ⟨⟨3474747154, 185752092672⟩, 20,
    [⟨⟨723089179, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3474747154 185752092672 :=
  path (face J) hinv route14r368 (by decide +kernel)

/-- Row (2,14), `t = 417 + 19683z`: buyer `3937169170 + 185752092672z`. -/
def route14r417 : Chain :=
  ⟨⟨3937169170, 185752092672⟩, 20,
    [⟨⟨409659220, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1036950706, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1228977586, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨3277273771, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3937169170 185752092672 :=
  path (face J) hinv route14r417 (by decide +kernel)

/-- Row (2,14), `t = 443 + 19683z`: buyer `4182535954 + 185752092672z`. -/
def route14r443 : Chain :=
  ⟨⟨4182535954, 185752092672⟩, 20,
    [⟨⟨330845131, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨1858904875, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨1468764379, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨870378868, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4182535954 185752092672 :=
  path (face J) hinv route14r443 (by decide +kernel)

/-- Row (2,14), `t = 471 + 19683z`: buyer `4446777106 + 185752092672z`. -/
def route14r471 : Chain :=
  ⟨⟨4446777106, 185752092672⟩, 20,
    [⟨⟨3513502900, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1756751572, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1850734036, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4446777106 185752092672 :=
  path (face J) hinv route14r471 (by decide +kernel)

/-- Row (2,14), `t = 485 + 19683z`: buyer `4578897682 + 185752092672z`. -/
def route14r485 : Chain :=
  ⟨⟨4578897682, 185752092672⟩, 20,
    [⟨⟨1205964820, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3811444372, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4578897682 185752092672 :=
  path (face J) hinv route14r485 (by decide +kernel)

/-- Row (2,14), `t = 508 + 19683z`: buyer `4795952914 + 185752092672z`. -/
def route14r508 : Chain :=
  ⟨⟨4795952914, 185752092672⟩, 20,
    [⟨⟨3992119723, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4795952914 185752092672 :=
  path (face J) hinv route14r508 (by decide +kernel)

/-- Row (2,14), `t = 557 + 19683z`: buyer `5258374930 + 185752092672z`. -/
def route14r557 : Chain :=
  ⟨⟨5258374930, 185752092672⟩, 20,
    [⟨⟨4436753842, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨4377036763, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨820694395, 28991029248⟩, false, 30, 30⟩], 20⟩

theorem row14r557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5258374930 185752092672 :=
  path (face J) hinv route14r557 (by decide +kernel)

/-- Row (2,14), `t = 562 + 19683z`: buyer `5305560850 + 185752092672z`. -/
def route14r562 : Chain :=
  ⟨⟨5305560850, 185752092672⟩, 20,
    [⟨⟨4716054091, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨414029332, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2046898, 71663616⟩, true, 15, 15⟩,
     ⟨⟨2208157012, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5305560850 185752092672 :=
  path (face J) hinv route14r562 (by decide +kernel)

/-- Row (2,14), `t = 576 + 19683z`: buyer `5437681426 + 185752092672z`. -/
def route14r576 : Chain :=
  ⟨⟨5437681426, 185752092672⟩, 20,
    [⟨⟨430129099, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨2546038315, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨44754580, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨4526290324, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5437681426 185752092672 :=
  path (face J) hinv route14r576 (by decide +kernel)

/-- Row (2,14), `t = 752 + 19683z`: buyer `7098625810 + 185752092672z`. -/
def route14r752 : Chain :=
  ⟨⟨7098625810, 185752092672⟩, 20,
    [⟨⟨5989465522, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨2492795890, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2954424763, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7098625810 185752092672 :=
  path (face J) hinv route14r752 (by decide +kernel)

/-- Row (2,14), `t = 798 + 19683z`: buyer `7532736274 + 185752092672z`. -/
def route14r798 : Chain :=
  ⟨⟨7532736274, 185752092672⟩, 20,
    [⟨⟨3526987627, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨881746939, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4463843860, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨3135100114, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7532736274 185752092672 :=
  path (face J) hinv route14r798 (by decide +kernel)

/-- Row (2,14), `t = 1088 + 19683z`: buyer `10269519634 + 185752092672z`. -/
def route14r1088 : Chain :=
  ⟨⟨10269519634, 185752092672⟩, 20,
    [⟨⟨8548280731, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r1088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10269519634 185752092672 :=
  path (face J) hinv route14r1088 (by decide +kernel)

/-- Row (2,14), `t = 1110 + 19683z`: buyer `10477137682 + 185752092672z`. -/
def route14r1110 : Chain :=
  ⟨⟨10477137682, 185752092672⟩, 20,
    [⟨⟨8840084914, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨2180275156, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3031579, 53747712⟩, false, 13, 13⟩,
     ⟨⟨2759410747, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r1110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10477137682 185752092672 :=
  path (face J) hinv route14r1110 (by decide +kernel)

/-- Row (2,14), `t = 1175 + 19683z`: buyer `11090554642 + 185752092672z`. -/
def route14r1175 : Chain :=
  ⟨⟨11090554642, 185752092672⟩, 20,
    [⟨⟨6572180530, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨4278763, 71663616⟩, true, 15, 15⟩,
     ⟨⟨9231704884, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r1175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11090554642 185752092672 :=
  path (face J) hinv route14r1175 (by decide +kernel)

/-- Row (2,14), `t = 1179 + 19683z`: buyer `11128303378 + 185752092672z`. -/
def route14r1179 : Chain :=
  ⟨⟨11128303378, 185752092672⟩, 20,
    [⟨⟨5861822356, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2198183410, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨4631563252, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9263126683, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r1179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11128303378 185752092672 :=
  path (face J) hinv route14r1179 (by decide +kernel)

/-- Row (2,14), `t = 1247 + 19683z`: buyer `11770031890 + 185752092672z`. -/
def route14r1247 : Chain :=
  ⟨⟨11770031890, 185752092672⟩, 20,
    [⟨⟨9797297266, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨10462250548, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨36327259, 573308928⟩, true, 18, 18⟩,
     ⟨⟨2066617396, 32614907904⟩, false, 27, 27⟩], 20⟩

theorem row14r1247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11770031890 185752092672 :=
  path (face J) hinv route14r1247 (by decide +kernel)

/-- Row (2,14), `t = 1270 + 19683z`: buyer `11987087122 + 185752092672z`. -/
def route14r1270 : Chain :=
  ⟨⟨11987087122, 185752092672⟩, 20,
    [⟨⟨9977972635, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r1270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11987087122 185752092672 :=
  path (face J) hinv route14r1270 (by decide +kernel)

/-- Row (2,14), `t = 1313 + 19683z`: buyer `12392886034 + 185752092672z`. -/
def route14r1313 : Chain :=
  ⟨⟨12392886034, 185752092672⟩, 20,
    [⟨⟨980296651, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨2447977492, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1934204338, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨5157878491, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r1313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12392886034 185752092672 :=
  path (face J) hinv route14r1313 (by decide +kernel)

/-- Row (2,14), `t = 1404 + 19683z`: buyer `13251669778 + 185752092672z`. -/
def route14r1404 : Chain :=
  ⟨⟨13251669778, 185752092672⟩, 20,
    [⟨⟨7852841362, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1656458731, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨6625834930, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5515301467, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r1404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13251669778 185752092672 :=
  path (face J) hinv route14r1404 (by decide +kernel)

/-- Row (2,14), `t = 1433 + 19683z`: buyer `13525348114 + 185752092672z`. -/
def route14r1433 : Chain :=
  ⟨⟨13525348114, 185752092672⟩, 20,
    [⟨⟨11258410987, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r1433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13525348114 185752092672 :=
  path (face J) hinv route14r1433 (by decide +kernel)

/-- Row (2,14), `t = 1487 + 19683z`: buyer `14034956050 + 185752092672z`. -/
def route14r1487 : Chain :=
  ⟨⟨14034956050, 185752092672⟩, 20,
    [⟨⟨1110186955, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨11682605323, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5841302644, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r1487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14034956050 185752092672 :=
  path (face J) hinv route14r1487 (by decide +kernel)

/-- Row (2,14), `t = 1592 + 19683z`: buyer `15025860370 + 185752092672z`. -/
def route14r1592 : Chain :=
  ⟨⟨15025860370, 185752092672⟩, 20,
    [⟨⟨12678069682, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨3957428242, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨371008891, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨2345142619, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨12507427540, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r1592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15025860370 185752092672 :=
  path (face J) hinv route14r1592 (by decide +kernel)

/-- Row (2,14), `t = 1596 + 19683z`: buyer `15063609106 + 185752092672z`. -/
def route14r1596 : Chain :=
  ⟨⟨15063609106, 185752092672⟩, 20,
    [⟨⟨3134712331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3347468722, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨185970475, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨3967370299, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r1596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15063609106 185752092672 :=
  path (face J) hinv route14r1596 (by decide +kernel)

/-- Row (2,14), `t = 1632 + 19683z`: buyer `15403347730 + 185752092672z`. -/
def route14r1632 : Chain :=
  ⟨⟨15403347730, 185752092672⟩, 20,
    [⟨⟨1602705691, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5409131410, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨676141426, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3422966194, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨6410822770, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r1632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15403347730 185752092672 :=
  path (face J) hinv route14r1632 (by decide +kernel)

/-- Row (2,14), `t = 1723 + 19683z`: buyer `16262131474 + 185752092672z`. -/
def route14r1723 : Chain :=
  ⟨⟨16262131474, 185752092672⟩, 20,
    [⟨⟨14455227979, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨951784498, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨7227613972, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨6768245746, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r1723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16262131474 185752092672 :=
  path (face J) hinv route14r1723 (by decide +kernel)

/-- Row (2,14), `t = 1839 + 19683z`: buyer `17356844818 + 185752092672z`. -/
def route14r1839 : Chain :=
  ⟨⟨17356844818, 185752092672⟩, 20,
    [⟨⟨1372953547, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨3611930932, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5022235, 53747712⟩, false, 13, 13⟩,
     ⟨⟨4571350075, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r1839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17356844818 185752092672 :=
  path (face J) hinv route14r1839 (by decide +kernel)

/-- Row (2,14), `t = 1922 + 19683z`: buyer `18140131090 + 185752092672z`. -/
def route14r1922 : Chain :=
  ⟨⟨18140131090, 185752092672⟩, 20,
    [⟨⟨6370196923, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2388823858, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨597205963, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨15099726043, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r1922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18140131090 185752092672 :=
  path (face J) hinv route14r1922 (by decide +kernel)

/-- Row (2,14), `t = 2100 + 19683z`: buyer `19819949842 + 185752092672z`. -/
def route14r2100 : Chain :=
  ⟨⟨19819949842, 185752092672⟩, 20,
    [⟨⟨870011515, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2477493748, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨16497996148, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r2100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19819949842 185752092672 :=
  path (face J) hinv route14r2100 (by decide +kernel)

/-- Row (2,14), `t = 2127 + 19683z`: buyer `20074753810 + 185752092672z`. -/
def route14r2127 : Chain :=
  ⟨⟨20074753810, 185752092672⟩, 20,
    [⟨⟨4177523323, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16710093298, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r2127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20074753810 185752092672 :=
  path (face J) hinv route14r2127 (by decide +kernel)

/-- Row (2,14), `t = 2195 + 19683z`: buyer `20716482322 + 185752092672z`. -/
def route14r2195 : Chain :=
  ⟨⟨20716482322, 185752092672⟩, 20,
    [⟨⟨10912385746, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨538883218, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17244263899, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r2195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20716482322 185752092672 :=
  path (face J) hinv route14r2195 (by decide +kernel)

/-- Row (2,14), `t = 2276 + 19683z`: buyer `21480894226 + 185752092672z`. -/
def route14r2276 : Chain :=
  ⟨⟨21480894226, 185752092672⟩, 20,
    [⟨⟨5657519467, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8940277675, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r2276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21480894226 185752092672 :=
  path (face J) hinv route14r2276 (by decide +kernel)

/-- Row (2,14), `t = 2321 + 19683z`: buyer `21905567506 + 185752092672z`. -/
def route14r2321 : Chain :=
  ⟨⟨21905567506, 185752092672⟩, 20,
    [⟨⟨1732764619, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨13675537963, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨9117025300, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r2321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21905567506 185752092672 :=
  path (face J) hinv route14r2321 (by decide +kernel)

/-- Row (2,14), `t = 2358 + 19683z`: buyer `22254743314 + 185752092672z`. -/
def route14r2358 : Chain :=
  ⟨⟨22254743314, 185752092672⟩, 20,
    [⟨⟨7815108754, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨976888594, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨18524702251, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r2358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22254743314 185752092672 :=
  path (face J) hinv route14r2358 (by decide +kernel)

/-- Row (2,14), `t = 2384 + 19683z`: buyer `22500110098 + 185752092672z`. -/
def route14r2384 : Chain :=
  ⟨⟨22500110098, 185752092672⟩, 20,
    [⟨⟨18984467890, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨21070061938, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨5267515186, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨987659092, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4682235988, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r2384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22500110098 185752092672 :=
  path (face J) hinv route14r2384 (by decide +kernel)

/-- Row (2,14), `t = 2412 + 19683z`: buyer `22764351250 + 185752092672z`. -/
def route14r2412 : Chain :=
  ⟨⟨22764351250, 185752092672⟩, 20,
    [⟨⟨9474448267, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7994065771, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨9474448276, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r2412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22764351250 185752092672 :=
  path (face J) hinv route14r2412 (by decide +kernel)

/-- Row (2,14), `t = 2426 + 19683z`: buyer `22896471826 + 185752092672z`. -/
def route14r2426 : Chain :=
  ⟨⟨22896471826, 185752092672⟩, 20,
    [⟨⟨4522759867, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1005057748, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨19058872852, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r2426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22896471826 185752092672 :=
  path (face J) hinv route14r2426 (by decide +kernel)

/-- Row (2,14), `t = 2573 + 19683z`: buyer `24283737874 + 185752092672z`. -/
def route14r2573 : Chain :=
  ⟨⟨24283737874, 185752092672⟩, 20,
    [⟨⟨1920881611, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨2526703003, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨799464619, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨7580108980, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨15160218004, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r2573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24283737874 185752092672 :=
  path (face J) hinv route14r2573 (by decide +kernel)

/-- Row (2,14), `t = 2648 + 19683z`: buyer `24991526674 + 185752092672z`. -/
def route14r2648 : Chain :=
  ⟨⟨24991526674, 185752092672⟩, 20,
    [⟨⟨1976868811, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨11107345195, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨8776173970, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10401391378, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r2648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24991526674 185752092672 :=
  path (face J) hinv route14r2648 (by decide +kernel)

/-- Row (2,14), `t = 2726 + 19683z`: buyer `25727627026 + 185752092672z`. -/
def route14r2726 : Chain :=
  ⟨⟨25727627026, 185752092672⟩, 20,
    [⟨⟨2035095499, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨12046223179, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨669234619, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2676938482, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r2726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25727627026 185752092672 :=
  path (face J) hinv route14r2726 (by decide +kernel)

/-- Row (2,14), `t = 2765 + 19683z`: buyer `26095677202 + 185752092672z`. -/
def route14r2765 : Chain :=
  ⟨⟨26095677202, 185752092672⟩, 20,
    [⟨⟨16291402795, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨286372315, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨5430467602, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r2765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26095677202 185752092672 :=
  path (face J) hinv route14r2765 (by decide +kernel)

/-- Row (2,14), `t = 2784 + 19683z`: buyer `26274983698 + 185752092672z`. -/
def route14r2784 : Chain :=
  ⟨⟨26274983698, 185752092672⟩, 20,
    [⟨⟨5190120235, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨10935561979, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r2784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26274983698 185752092672 :=
  path (face J) hinv route14r2784 (by decide +kernel)

/-- Row (2,14), `t = 2946 + 19683z`: buyer `27803807506 + 185752092672z`. -/
def route14r2946 : Chain :=
  ⟨⟨27803807506, 185752092672⟩, 20,
    [⟨⟨5492110123, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨19527502258, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨6178623922, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5785926715, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r2946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27803807506 185752092672 :=
  path (face J) hinv route14r2946 (by decide +kernel)

/-- Row (2,14), `t = 2988 + 19683z`: buyer `28200169234 + 185752092672z`. -/
def route14r2988 : Chain :=
  ⟨⟨28200169234, 185752092672⟩, 20,
    [⟨⟨11736817867, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6266704267, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨8802613387, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨13203920116, 86973087744⟩, false, 30, 30⟩], 20⟩

theorem row14r2988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28200169234 185752092672 :=
  path (face J) hinv route14r2988 (by decide +kernel)

/-- Row (2,14), `t = 3068 + 19683z`: buyer `28955143954 + 185752092672z`. -/
def route14r3068 : Chain :=
  ⟨⟨28955143954, 185752092672⟩, 20,
    [⟨⟨2290397131, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨6025517947, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3619393012, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨10168061554, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨27114830731, 173946175488⟩, true, 31, 31⟩], 20⟩

theorem row14r3068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28955143954 185752092672 :=
  path (face J) hinv route14r3068 (by decide +kernel)

/-- Row (2,14), `t = 3110 + 19683z`: buyer `29351505682 + 185752092672z`. -/
def route14r3110 : Chain :=
  ⟨⟨29351505682, 185752092672⟩, 20,
    [⟨⟨3435750091, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨90591067, 573308928⟩, true, 18, 18⟩,
     ⟨⟨12216000331, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r3110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29351505682 185752092672 :=
  path (face J) hinv route14r3110 (by decide +kernel)

/-- Row (2,14), `t = 3527 + 19683z`: buyer `33286811410 + 185752092672z`. -/
def route14r3527 : Chain :=
  ⟨⟨33286811410, 185752092672⟩, 20,
    [⟨⟨13853861659, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r3527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33286811410 185752092672 :=
  path (face J) hinv route14r3527 (by decide +kernel)

/-- Row (2,14), `t = 3573 + 19683z`: buyer `33720921874 + 185752092672z`. -/
def route14r3573 : Chain :=
  ⟨⟨33720921874, 185752092672⟩, 20,
    [⟨⟨5920820299, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4440615220, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨21051805483, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨14034537010, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r3573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33720921874 185752092672 :=
  path (face J) hinv route14r3573 (by decide +kernel)

/-- Row (2,14), `t = 3624 + 19683z`: buyer `34202218258 + 185752092672z`. -/
def route14r3624 : Chain :=
  ⟨⟨34202218258, 185752092672⟩, 20,
    [⟨⟨2705448907, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨2533497652, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨333629362, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨28469701972, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r3624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34202218258 185752092672 :=
  path (face J) hinv route14r3624 (by decide +kernel)

/-- Row (2,14), `t = 3671 + 19683z`: buyer `34645765906 + 185752092672z`. -/
def route14r3671 : Chain :=
  ⟨⟨34645765906, 185752092672⟩, 20,
    [⟨⟨14419454059, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r3671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34645765906 185752092672 :=
  path (face J) hinv route14r3671 (by decide +kernel)

/-- Row (2,14), `t = 3689 + 19683z`: buyer `34815635218 + 185752092672z`. -/
def route14r3689 : Chain :=
  ⟨⟨34815635218, 185752092672⟩, 20,
    [⟨⟨2753971147, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨7245076564, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7245076555, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r3689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34815635218 185752092672 :=
  path (face J) hinv route14r3689 (by decide +kernel)

/-- Row (2,14), `t = 3762 + 19683z`: buyer `35504549650 + 185752092672z`. -/
def route14r3762 : Chain :=
  ⟨⟨35504549650, 185752092672⟩, 20,
    [⟨⟨29956963762, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨33247973323, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨346333051, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨14776877035, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r3762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35504549650 185752092672 :=
  path (face J) hinv route14r3762 (by decide +kernel)

/-- Row (2,14), `t = 3783 + 19683z`: buyer `35702730514 + 185752092672z`. -/
def route14r3783 : Chain :=
  ⟨⟨35702730514, 185752092672⟩, 20,
    [⟨⟨30124178866, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨29718718516, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4701594196, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨9403188283, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r3783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35702730514 185752092672 :=
  path (face J) hinv route14r3783 (by decide +kernel)

/-- Row (2,14), `t = 3800 + 19683z`: buyer `35863162642 + 185752092672z`. -/
def route14r3800 : Chain :=
  ⟨⟨35863162642, 185752092672⟩, 20,
    [⟨⟨33583793842, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨7463065051, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8395948180, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨14926130587, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r3800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35863162642 185752092672 :=
  path (face J) hinv route14r3800 (by decide +kernel)

/-- Row (2,14), `t = 4026 + 19683z`: buyer `37995966226 + 185752092672z`. -/
def route14r4026 : Chain :=
  ⟨⟨37995966226, 185752092672⟩, 20,
    [⟨⟨3953449108, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1976724523, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10007168059, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r4026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37995966226 185752092672 :=
  path (face J) hinv route14r4026 (by decide +kernel)

/-- Row (2,14), `t = 4041 + 19683z`: buyer `38137523986 + 185752092672z`. -/
def route14r4041 : Chain :=
  ⟨⟨38137523986, 185752092672⟩, 20,
    [⟨⟨2511112690, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨31745424628, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38137523986 185752092672 :=
  path (face J) hinv route14r4041 (by decide +kernel)

/-- Row (2,14), `t = 4045 + 19683z`: buyer `38175272722 + 185752092672z`. -/
def route14r4045 : Chain :=
  ⟨⟨38175272722, 185752092672⟩, 20,
    [⟨⟨33933575755, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨31776846427, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r4045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38175272722 185752092672 :=
  path (face J) hinv route14r4045 (by decide +kernel)

/-- Row (2,14), `t = 4068 + 19683z`: buyer `38392327954 + 185752092672z`. -/
def route14r4068 : Chain :=
  ⟨⟨38392327954, 185752092672⟩, 20,
    [⟨⟨7989380443, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨947958715, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨31957521778, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38392327954 185752092672 :=
  path (face J) hinv route14r4068 (by decide +kernel)

/-- Row (2,14), `t = 4136 + 19683z`: buyer `39034056466 + 185752092672z`. -/
def route14r4136 : Chain :=
  ⟨⟨39034056466, 185752092672⟩, 20,
    [⟨⟨3087654859, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨20561149108, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6853716370, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨21956656852, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨32491692379, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39034056466 185752092672 :=
  path (face J) hinv route14r4136 (by decide +kernel)

/-- Row (2,14), `t = 4217 + 19683z`: buyer `39798468370 + 185752092672z`. -/
def route14r4217 : Chain :=
  ⟨⟨39798468370, 185752092672⟩, 20,
    [⟨⟨37268981803, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨16563991915, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r4217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39798468370 185752092672 :=
  path (face J) hinv route14r4217 (by decide +kernel)

/-- Row (2,14), `t = 4325 + 19683z`: buyer `40817684242 + 185752092672z`. -/
def route14r4325 : Chain :=
  ⟨⟨40817684242, 185752092672⟩, 20,
    [⟨⟨3228742603, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨21500673202, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1133824564, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8494093108, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40817684242 185752092672 :=
  path (face J) hinv route14r4325 (by decide +kernel)

/-- Row (2,14), `t = 4458 + 19683z`: buyer `42072829714 + 185752092672z`. -/
def route14r4458 : Chain :=
  ⟨⟨42072829714, 185752092672⟩, 20,
    [⟨⟨19699395346, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2188821682, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨35021147284, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42072829714 185752092672 :=
  path (face J) hinv route14r4458 (by decide +kernel)

/-- Row (2,14), `t = 4535 + 19683z`: buyer `42799492882 + 185752092672z`. -/
def route14r4535 : Chain :=
  ⟨⟨42799492882, 185752092672⟩, 20,
    [⟨⟨3385506763, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨15029725906, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨5349936628, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨2818073611, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨17813008468, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r4535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42799492882 185752092672 :=
  path (face J) hinv route14r4535 (by decide +kernel)

/-- Row (2,14), `t = 4549 + 19683z`: buyer `42931613458 + 185752092672z`. -/
def route14r4549 : Chain :=
  ⟨⟨42931613458, 185752092672⟩, 20,
    [⟨⟨38161434187, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41925403, 181398528⟩, false, 10, 10⟩,
     ⟨⟨942257620, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨35735993236, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42931613458 185752092672 :=
  path (face J) hinv route14r4549 (by decide +kernel)

/-- Row (2,14), `t = 4706 + 19683z`: buyer `44413251346 + 185752092672z`. -/
def route14r4706 : Chain :=
  ⟨⟨44413251346, 185752092672⟩, 20,
    [⟨⟨27726974155, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨4386493963, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨9242324722, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44413251346 185752092672 :=
  path (face J) hinv route14r4706 (by decide +kernel)

/-- Row (2,14), `t = 4725 + 19683z`: buyer `44592557842 + 185752092672z`. -/
def route14r4725 : Chain :=
  ⟨⟨44592557842, 185752092672⟩, 20,
    [⟨⟨18559276210, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18559276219, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r4725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44592557842 185752092672 :=
  path (face J) hinv route14r4725 (by decide +kernel)

/-- Row (2,14), `t = 4746 + 19683z`: buyer `44790738706 + 185752092672z`. -/
def route14r4746 : Chain :=
  ⟨⟨44790738706, 185752092672⟩, 20,
    [⟨⟨37283516875, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41943956500, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r4746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44790738706 185752092672 :=
  path (face J) hinv route14r4746 (by decide +kernel)

/-- Row (2,14), `t = 4755 + 19683z`: buyer `44875673362 + 185752092672z`. -/
def route14r4755 : Chain :=
  ⟨⟨44875673362, 185752092672⟩, 20,
    [⟨⟨37863849394, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨18677107963, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18931924756, 78364164096⟩, true, 14, 14⟩,
     ⟨⟨554020651, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨11819107387, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r4755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44875673362 185752092672 :=
  path (face J) hinv route14r4755 (by decide +kernel)

/-- Row (2,14), `t = 4787 + 19683z`: buyer `45177663250 + 185752092672z`. -/
def route14r4787 : Chain :=
  ⟨⟨45177663250, 185752092672⟩, 20,
    [⟨⟨3573623755, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨18802795186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21153144628, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨495776827, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨42306288562, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨10576572283, 43486543872⟩, false, 29, 29⟩], 20⟩

theorem row14r4787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45177663250 185752092672 :=
  path (face J) hinv route14r4787 (by decide +kernel)

/-- Row (2,14), `t = 4796 + 19683z`: buyer `45262597906 + 185752092672z`. -/
def route14r4796 : Chain :=
  ⟨⟨45262597906, 185752092672⟩, 20,
    [⟨⟨3580342219, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨8940760084, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨18838144459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9419072347, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45262597906 185752092672 :=
  path (face J) hinv route14r4796 (by decide +kernel)

/-- Row (2,14), `t = 4887 + 19683z`: buyer `46121381650 + 185752092672z`. -/
def route14r4887 : Chain :=
  ⟨⟨46121381650, 185752092672⟩, 20,
    [⟨⟨27331189138, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨5765172715, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨23060690866, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨9597783835, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r4887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46121381650 185752092672 :=
  path (face J) hinv route14r4887 (by decide +kernel)

/-- Row (2,14), `t = 4898 + 19683z`: buyer `46225190674 + 185752092672z`. -/
def route14r4898 : Chain :=
  ⟨⟨46225190674, 185752092672⟩, 20,
    [⟨⟨21938908852, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28858158964, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨38477545291, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r4898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46225190674 185752092672 :=
  path (face J) hinv route14r4898 (by decide +kernel)

/-- Row (2,14), `t = 4970 + 19683z`: buyer `46904667922 + 185752092672z`. -/
def route14r4970 : Chain :=
  ⟨⟨46904667922, 185752092672⟩, 20,
    [⟨⟨39575813554, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨4880392210, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7320588148, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨29282352562, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨39043137691, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r4970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46904667922 185752092672 :=
  path (face J) hinv route14r4970 (by decide +kernel)

/-- Row (2,14), `t = 4978 + 19683z`: buyer `46980165394 + 185752092672z`. -/
def route14r4978 : Chain :=
  ⟨⟨46980165394, 185752092672⟩, 20,
    [⟨⟨39639514546, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨10998557236, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨39105981298, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨16497835858, 65229815808⟩, false, 28, 28⟩], 20⟩

theorem row14r4978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46980165394 185752092672 :=
  path (face J) hinv route14r4978 (by decide +kernel)

/-- Row (2,14), `t = 5040 + 19683z`: buyer `47565270802 + 185752092672z`. -/
def route14r5040 : Chain :=
  ⟨⟨47565270802, 185752092672⟩, 20,
    [⟨⟨3762487243, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨9898254802, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1174451131, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨29694764395, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r5040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47565270802 185752092672 :=
  path (face J) hinv route14r5040 (by decide +kernel)

/-- Row (2,14), `t = 5057 + 19683z`: buyer `47725702930 + 185752092672z`. -/
def route14r5057 : Chain :=
  ⟨⟨47725702930, 185752092672⟩, 20,
    [⟨⟨40268561842, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨39726561835, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨39726561844, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47725702930 185752092672 :=
  path (face J) hinv route14r5057 (by decide +kernel)

/-- Row (2,14), `t = 5120 + 19683z`: buyer `48320245522 + 185752092672z`. -/
def route14r5120 : Chain :=
  ⟨⟨48320245522, 185752092672⟩, 20,
    [⟨⟨3822206923, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨9544739860, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨16968426418, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨5027681899, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r5120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48320245522 185752092672 :=
  path (face J) hinv route14r5120 (by decide +kernel)

/-- Row (2,14), `t = 5133 + 19683z`: buyer `48442928914 + 185752092672z`. -/
def route14r5133 : Chain :=
  ⟨⟨48442928914, 185752092672⟩, 20,
    [⟨⟨40323576043, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r5133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48442928914 185752092672 :=
  path (face J) hinv route14r5133 (by decide +kernel)

/-- Row (2,14), `t = 5175 + 19683z`: buyer `48839290642 + 185752092672z`. -/
def route14r5175 : Chain :=
  ⟨⟨48839290642, 185752092672⟩, 20,
    [⟨⟨10163376235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24419645362, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨19294534603, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨45735193108, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨22867596532, 86973087744⟩, false, 30, 30⟩], 20⟩

theorem row14r5175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48839290642 185752092672 :=
  path (face J) hinv route14r5175 (by decide +kernel)

/-- Row (2,14), `t = 5224 + 19683z`: buyer `49301712658 + 185752092672z`. -/
def route14r5224 : Chain :=
  ⟨⟨49301712658, 185752092672⟩, 20,
    [⟨⟨43823744587, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41038421995, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r5224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49301712658 185752092672 :=
  path (face J) hinv route14r5224 (by decide +kernel)

/-- Row (2,14), `t = 5241 + 19683z`: buyer `49462144786 + 185752092672z`. -/
def route14r5241 : Chain :=
  ⟨⟨49462144786, 185752092672⟩, 20,
    [⟨⟨5146495579, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13027066939, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r5241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49462144786 185752092672 :=
  path (face J) hinv route14r5241 (by decide +kernel)

/-- Row (2,14), `t = 5315 + 19683z`: buyer `50160496402 + 185752092672z`. -/
def route14r5315 : Chain :=
  ⟨⟨50160496402, 185752092672⟩, 20,
    [⟨⟨19816492402, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨489296107, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨41753267947, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50160496402 185752092672 :=
  path (face J) hinv route14r5315 (by decide +kernel)

/-- Row (2,14), `t = 5369 + 19683z`: buyer `50670104338 + 185752092672z`. -/
def route14r5369 : Chain :=
  ⟨⟨50670104338, 185752092672⟩, 20,
    [⟨⟨4008084427, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨21088731124, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r5369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50670104338 185752092672 :=
  path (face J) hinv route14r5369 (by decide +kernel)

/-- Row (2,14), `t = 5406 + 19683z`: buyer `51019280146 + 185752092672z`. -/
def route14r5406 : Chain :=
  ⟨⟨51019280146, 185752092672⟩, 20,
    [⟨⟨42468113899, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51019280146 185752092672 :=
  path (face J) hinv route14r5406 (by decide +kernel)

/-- Row (2,14), `t = 5459 + 19683z`: buyer `51519450898 + 185752092672z`. -/
def route14r5459 : Chain :=
  ⟨⟨51519450898, 185752092672⟩, 20,
    [⟨⟨9045939250, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨42884452747, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r5459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51519450898 185752092672 :=
  path (face J) hinv route14r5459 (by decide +kernel)

/-- Row (2,14), `t = 5460 + 19683z`: buyer `51528888082 + 185752092672z`. -/
def route14r5460 : Chain :=
  ⟨⟨51528888082, 185752092672⟩, 20,
    [⟨⟨4076015563, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨20357091604, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨12063461707, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨21446154100, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r5460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51528888082 185752092672 :=
  path (face J) hinv route14r5460 (by decide +kernel)

/-- Row (2,14), `t = 5474 + 19683z`: buyer `51661008658 + 185752092672z`. -/
def route14r5474 : Chain :=
  ⟨⟨51661008658, 185752092672⟩, 20,
    [⟨⟨5102321842, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1275580459, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨32251713355, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨43002284500, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51661008658 185752092672 :=
  path (face J) hinv route14r5474 (by decide +kernel)

/-- Row (2,14), `t = 5484 + 19683z`: buyer `51755380498 + 185752092672z`. -/
def route14r5484 : Chain :=
  ⟨⟨51755380498, 185752092672⟩, 20,
    [⟨⟨4093931467, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨21540419506, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10770209803, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13631046715, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r5484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51755380498 185752092672 :=
  path (face J) hinv route14r5484 (by decide +kernel)

/-- Row (2,14), `t = 5552 + 19683z`: buyer `52397109010 + 185752092672z`. -/
def route14r5552 : Chain :=
  ⟨⟨52397109010, 185752092672⟩, 20,
    [⟨⟨4144693195, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨12266721460, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5451876235, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2725938100, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r5552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52397109010 185752092672 :=
  path (face J) hinv route14r5552 (by decide +kernel)

/-- Row (2,14), `t = 5696 + 19683z`: buyer `53756063506 + 185752092672z`. -/
def route14r5696 : Chain :=
  ⟨⟨53756063506, 185752092672⟩, 20,
    [⟨⟨28315951147, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨52496155, 181398528⟩, false, 10, 10⟩,
     ⟨⟨22373096923, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5593274299, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨22373097202, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r5696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53756063506 185752092672 :=
  path (face J) hinv route14r5696 (by decide +kernel)

/-- Row (2,14), `t = 5707 + 19683z`: buyer `53859872530 + 185752092672z`. -/
def route14r5707 : Chain :=
  ⟨⟨53859872530, 185752092672⟩, 20,
    [⟨⟨33624453259, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨33624453268, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨11208151090, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18913754962, 65229815808⟩, false, 28, 28⟩], 20⟩

theorem row14r5707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53859872530 185752092672 :=
  path (face J) hinv route14r5707 (by decide +kernel)

/-- Row (2,14), `t = 5741 + 19683z`: buyer `54180736786 + 185752092672z`. -/
def route14r5741 : Chain :=
  ⟨⟨54180736786, 185752092672⟩, 20,
    [⟨⟨4285780939, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨9513215794, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨33824766898, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨22549844827, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r5741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54180736786 185752092672 :=
  path (face J) hinv route14r5741 (by decide +kernel)

/-- Row (2,14), `t = 5804 + 19683z`: buyer `54775279378 + 185752092672z`. -/
def route14r5804 : Chain :=
  ⟨⟨54775279378, 185752092672⟩, 20,
    [⟨⟨51293905867, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨10819808299, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨3205869067, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨45594583003, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r5804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54775279378 185752092672 :=
  path (face J) hinv route14r5804 (by decide +kernel)

/-- Row (2,14), `t = 5876 + 19683z`: buyer `55454756626 + 185752092672z`. -/
def route14r5876 : Chain :=
  ⟨⟨55454756626, 185752092672⟩, 20,
    [⟨⟨46789950898, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨12982549330, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨46160175403, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r5876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55454756626 185752092672 :=
  path (face J) hinv route14r5876 (by decide +kernel)

/-- Row (2,14), `t = 5895 + 19683z`: buyer `55634063122 + 185752092672z`. -/
def route14r5895 : Chain :=
  ⟨⟨55634063122, 185752092672⟩, 20,
    [⟨⟨5494722283, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨46309428955, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r5895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55634063122 185752092672 :=
  path (face J) hinv route14r5895 (by decide +kernel)

/-- Row (2,14), `t = 5903 + 19683z`: buyer `55709560594 + 185752092672z`. -/
def route14r5903 : Chain :=
  ⟨⟨55709560594, 185752092672⟩, 20,
    [⟨⟨4406713291, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨52168806667, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨16506536491, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨11593068139, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r5903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55709560594 185752092672 :=
  path (face J) hinv route14r5903 (by decide +kernel)

/-- Row (2,14), `t = 5982 + 19683z`: buyer `56455098130 + 185752092672z`. -/
def route14r5982 : Chain :=
  ⟨⟨56455098130, 185752092672⟩, 20,
    [⟨⟨4465686475, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨17622319924, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨46992853108, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r5982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56455098130 185752092672 :=
  path (face J) hinv route14r5982 (by decide +kernel)

/-- Row (2,14), `t = 6119 + 19683z`: buyer `57747992338 + 185752092672z`. -/
def route14r6119 : Chain :=
  ⟨⟨57747992338, 185752092672⟩, 20,
    [⟨⟨27038840491, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨475292107, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨13519420363, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨6008631220, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r6119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57747992338 185752092672 :=
  path (face J) hinv route14r6119 (by decide +kernel)

/-- Row (2,14), `t = 6131 + 19683z`: buyer `57861238546 + 185752092672z`. -/
def route14r6131 : Chain :=
  ⟨⟨57861238546, 185752092672⟩, 20,
    [⟨⟨12040828786, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨54183729556, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r6131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57861238546 185752092672 :=
  path (face J) hinv route14r6131 (by decide +kernel)

/-- Row (2,14), `t = 6213 + 19683z`: buyer `58635087634 + 185752092672z`. -/
def route14r6213 : Chain :=
  ⟨⟨58635087634, 185752092672⟩, 20,
    [⟨⟨4638127051, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨52120077940, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨6100932763, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2287849771, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨15442986043, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r6213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58635087634 185752092672 :=
  path (face J) hinv route14r6213 (by decide +kernel)

/-- Row (2,14), `t = 6530 + 19683z`: buyer `61626674962 + 185752092672z`. -/
def route14r6530 : Chain :=
  ⟨⟨61626674962, 185752092672⟩, 20,
    [⟨⟨24346340722, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨14427461170, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨25648819858, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r6530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61626674962 185752092672 :=
  path (face J) hinv route14r6530 (by decide +kernel)

/-- Row (2,14), `t = 6619 + 19683z`: buyer `62466584338 + 185752092672z`. -/
def route14r6619 : Chain :=
  ⟨⟨62466584338, 185752092672⟩, 20,
    [⟨⟨55525852747, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨7312046482, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨25998387508, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨51996774772, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r6619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62466584338 185752092672 :=
  path (face J) hinv route14r6619 (by decide +kernel)

/-- Row (2,14), `t = 6621 + 19683z`: buyer `62485458706 + 185752092672z`. -/
def route14r6621 : Chain :=
  ⟨⟨62485458706, 185752092672⟩, 20,
    [⟨⟨4942697419, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨4628552500, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨54240850, 161243136⟩, false, 13, 13⟩,
     ⟨⟨21942767476, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨26006242834, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r6621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62485458706 185752092672 :=
  path (face J) hinv route14r6621 (by decide +kernel)

/-- Row (2,14), `t = 6647 + 19683z`: buyer `62730825490 + 185752092672z`. -/
def route14r6647 : Chain :=
  ⟨⟨62730825490, 185752092672⟩, 20,
    [⟨⟨39162545524, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨14685954580, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨13054181842, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r6647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62730825490 185752092672 :=
  path (face J) hinv route14r6647 (by decide +kernel)

/-- Row (2,14), `t = 6660 + 19683z`: buyer `62853508882 + 185752092672z`. -/
def route14r6660 : Chain :=
  ⟨⟨62853508882, 185752092672⟩, 20,
    [⟨⟨13079712052, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨52318848331, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨19619568082, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r6660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62853508882 185752092672 :=
  path (face J) hinv route14r6660 (by decide +kernel)

/-- Row (2,14), `t = 6839 + 19683z`: buyer `64542764818 + 185752092672z`. -/
def route14r6839 : Chain :=
  ⟨⟨64542764818, 185752092672⟩, 20,
    [⟨⟨40293730324, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨10073432539, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨53724973771, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r6839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64542764818 185752092672 :=
  path (face J) hinv route14r6839 (by decide +kernel)

/-- Row (2,14), `t = 6992 + 19683z`: buyer `65986653970 + 185752092672z`. -/
def route14r6992 : Chain :=
  ⟨⟨65986653970, 185752092672⟩, 20,
    [⟨⟨20597571604, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨41195143387, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨46344536299, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨27463428811, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r6992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65986653970 185752092672 :=
  path (face J) hinv route14r6992 (by decide +kernel)

/-- Row (2,14), `t = 7002 + 19683z`: buyer `66081025810 + 185752092672z`. -/
def route14r7002 : Chain :=
  ⟨⟨66081025810, 185752092672⟩, 20,
    [⟨⟨55005412123, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r7002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66081025810 185752092672 :=
  path (face J) hinv route14r7002 (by decide +kernel)

/-- Row (2,14), `t = 7083 + 19683z`: buyer `66845437714 + 185752092672z`. -/
def route14r7083 : Chain :=
  ⟨⟨66845437714, 185752092672⟩, 20,
    [⟨⟨56400838066, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨3912307282, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨27820851787, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r7083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66845437714 185752092672 :=
  path (face J) hinv route14r7083 (by decide +kernel)

/-- Row (2,14), `t = 7089 + 19683z`: buyer `66902060818 + 185752092672z`. -/
def route14r7089 : Chain :=
  ⟨⟨66902060818, 185752092672⟩, 20,
    [⟨⟨6961104532, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨55688836276, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66902060818 185752092672 :=
  path (face J) hinv route14r7089 (by decide +kernel)

/-- Row (2,14), `t = 7184 + 19683z`: buyer `67798593298 + 185752092672z`. -/
def route14r7184 : Chain :=
  ⟨⟨67798593298, 185752092672⟩, 20,
    [⟨⟨56435104027, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7184_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67798593298 185752092672 :=
  path (face J) hinv route14r7184 (by decide +kernel)

/-- Row (2,14), `t = 7193 + 19683z`: buyer `67883527954 + 185752092672z`. -/
def route14r7193 : Chain :=
  ⟨⟨67883527954, 185752092672⟩, 20,
    [⟨⟨14126450770, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8485441003, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨33941764018, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨7063225291, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨42379352308, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r7193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67883527954 185752092672 :=
  path (face J) hinv route14r7193 (by decide +kernel)

/-- Row (2,14), `t = 7206 + 19683z`: buyer `68006211346 + 185752092672z`. -/
def route14r7206 : Chain :=
  ⟨⟨68006211346, 185752092672⟩, 20,
    [⟨⟨56607923890, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨63683914420, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r7206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68006211346 185752092672 :=
  path (face J) hinv route14r7206 (by decide +kernel)

/-- Row (2,14), `t = 7334 + 19683z`: buyer `69214170898 + 185752092672z`. -/
def route14r7334 : Chain :=
  ⟨⟨69214170898, 185752092672⟩, 20,
    [⟨⟨58399456690, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨64815099211, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨34607085490, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨8651771371, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨7201677691, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r7334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69214170898 185752092672 :=
  path (face J) hinv route14r7334 (by decide +kernel)

/-- Row (2,14), `t = 7347 + 19683z`: buyer `69336854290 + 185752092672z`. -/
def route14r7347 : Chain :=
  ⟨⟨69336854290, 185752092672⟩, 20,
    [⟨⟨36523116658, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨57715542379, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69336854290 185752092672 :=
  path (face J) hinv route14r7347 (by decide +kernel)

/-- Row (2,14), `t = 7401 + 19683z`: buyer `69846462226 + 185752092672z`. -/
def route14r7401 : Chain :=
  ⟨⟨69846462226, 185752092672⟩, 20,
    [⟨⟨13796832043, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨49055402827, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨8730807796, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨29069868340, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r7401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69846462226 185752092672 :=
  path (face J) hinv route14r7401 (by decide +kernel)

/-- Row (2,14), `t = 7492 + 19683z`: buyer `70705245970 + 185752092672z`. -/
def route14r7492 : Chain :=
  ⟨⟨70705245970, 185752092672⟩, 20,
    [⟨⟨9310978891, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3678411412, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨29427291316, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r7492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70705245970 185752092672 :=
  path (face J) hinv route14r7492 (by decide +kernel)

/-- Row (2,14), `t = 7506 + 19683z`: buyer `70837366546 + 185752092672z`. -/
def route14r7506 : Chain :=
  ⟨⟨70837366546, 185752092672⟩, 20,
    [⟨⟨41977698706, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨12437836660, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨24875673364, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨44223420052, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨58964558932, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70837366546 185752092672 :=
  path (face J) hinv route14r7506 (by decide +kernel)

/-- Row (2,14), `t = 7544 + 19683z`: buyer `71195979538 + 185752092672z`. -/
def route14r7544 : Chain :=
  ⟨⟨71195979538, 185752092672⟩, 20,
    [⟨⟨7407883252, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨59263066036, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71195979538 185752092672 :=
  path (face J) hinv route14r7544 (by decide +kernel)

/-- Row (2,14), `t = 7671 + 19683z`: buyer `72394501906 + 185752092672z`. -/
def route14r7671 : Chain :=
  ⟨⟨72394501906, 185752092672⟩, 20,
    [⟨⟨5726518219, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨1883147131, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨25422486292, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨22597765426, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨19066864699, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r7671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72394501906 185752092672 :=
  path (face J) hinv route14r7671 (by decide +kernel)

/-- Row (2,14), `t = 7673 + 19683z`: buyer `72413376274 + 185752092672z`. -/
def route14r7673 : Chain :=
  ⟨⟨72413376274, 185752092672⟩, 20,
    [⟨⟨19071835723, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨30138209524, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2825457076, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨60276419083, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r7673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72413376274 185752092672 :=
  path (face J) hinv route14r7673 (by decide +kernel)

/-- Row (2,14), `t = 7674 + 19683z`: buyer `72422813458 + 185752092672z`. -/
def route14r7674 : Chain :=
  ⟨⟨72422813458, 185752092672⟩, 20,
    [⟨⟨45213205915, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨25432428340, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨30142137268, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r7674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72422813458 185752092672 :=
  path (face J) hinv route14r7674 (by decide +kernel)

/-- Row (2,14), `t = 7682 + 19683z`: buyer `72498310930 + 185752092672z`. -/
def route14r7682 : Chain :=
  ⟨⟨72498310930, 185752092672⟩, 20,
    [⟨⟨30173559067, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r7682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72498310930 185752092672 :=
  path (face J) hinv route14r7682 (by decide +kernel)

/-- Row (2,14), `t = 7982 + 19683z`: buyer `75329466130 + 185752092672z`. -/
def route14r7982 : Chain :=
  ⟨⟨75329466130, 185752092672⟩, 20,
    [⟨⟨5958678475, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨15675938290, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3918984571, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r7982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75329466130 185752092672 :=
  path (face J) hinv route14r7982 (by decide +kernel)

/-- Row (2,14), `t = 7993 + 19683z`: buyer `75433275154 + 185752092672z`. -/
def route14r7993 : Chain :=
  ⟨⟨75433275154, 185752092672⟩, 20,
    [⟨⟨8829866683, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨17659733131, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6286106260, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨31395081547, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨35319466738, 86973087744⟩, false, 30, 30⟩], 20⟩

theorem row14r7993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75433275154 185752092672 :=
  path (face J) hinv route14r7993 (by decide +kernel)

/-- Row (2,14), `t = 8038 + 19683z`: buyer `75857948434 + 185752092672z`. -/
def route14r8038 : Chain :=
  ⟨⟨75857948434, 185752092672⟩, 20,
    [⟨⟨6659682715, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨17759153908, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨31571829172, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r8038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75857948434 185752092672 :=
  path (face J) hinv route14r8038 (by decide +kernel)

/-- Row (2,14), `t = 8090 + 19683z`: buyer `76348682002 + 185752092672z`. -/
def route14r8090 : Chain :=
  ⟨⟨76348682002, 185752092672⟩, 20,
    [⟨⟨63552141739, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r8090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76348682002 185752092672 :=
  path (face J) hinv route14r8090 (by decide +kernel)

/-- Row (2,14), `t = 8099 + 19683z`: buyer `76433616658 + 185752092672z`. -/
def route14r8099 : Chain :=
  ⟨⟨76433616658, 185752092672⟩, 20,
    [⟨⟨71575695883, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨31811420395, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r8099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76433616658 185752092672 :=
  path (face J) hinv route14r8099 (by decide +kernel)

/-- Row (2,14), `t = 8109 + 19683z`: buyer `76527988498 + 185752092672z`. -/
def route14r8109 : Chain :=
  ⟨⟨76527988498, 185752092672⟩, 20,
    [⟨⟨63701395291, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r8109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76527988498 185752092672 :=
  path (face J) hinv route14r8109 (by decide +kernel)

/-- Row (2,14), `t = 8132 + 19683z`: buyer `76745043730 + 185752092672z`. -/
def route14r8132 : Chain :=
  ⟨⟨76745043730, 185752092672⟩, 20,
    [⟨⟨53900497099, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨15970517659, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r8132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76745043730 185752092672 :=
  path (face J) hinv route14r8132 (by decide +kernel)

/-- Row (2,14), `t = 8190 + 19683z`: buyer `77292400402 + 185752092672z`. -/
def route14r8190 : Chain :=
  ⟨⟨77292400402, 185752092672⟩, 20,
    [⟨⟨27142461595, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨32168843371, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r8190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77292400402 185752092672 :=
  path (face J) hinv route14r8190 (by decide +kernel)

/-- Row (2,14), `t = 8298 + 19683z`: buyer `78311616274 + 185752092672z`. -/
def route14r8298 : Chain :=
  ⟨⟨78311616274, 185752092672⟩, 20,
    [⟨⟨65186075314, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨16296518827, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16296518836, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r8298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78311616274 185752092672 :=
  path (face J) hinv route14r8298 (by decide +kernel)

/-- Row (2,14), `t = 8363 + 19683z`: buyer `78925033234 + 185752092672z`. -/
def route14r8363 : Chain :=
  ⟨⟨78925033234, 185752092672⟩, 20,
    [⟨⟨31180260043, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨65696679595, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r8363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78925033234 185752092672 :=
  path (face J) hinv route14r8363 (by decide +kernel)

/-- Row (2,14), `t = 8417 + 19683z`: buyer `79434641170 + 185752092672z`. -/
def route14r8417 : Chain :=
  ⟨⟨79434641170, 185752092672⟩, 20,
    [⟨⟨33060436939, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24795327691, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨33511489300, 78364164096⟩, true, 14, 14⟩,
     ⟨⟨33060436948, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r8417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79434641170 185752092672 :=
  path (face J) hinv route14r8417 (by decide +kernel)

/-- Row (2,14), `t = 8522 + 19683z`: buyer `80425545490 + 185752092672z`. -/
def route14r8522 : Chain :=
  ⟨⟨80425545490, 185752092672⟩, 20,
    [⟨⟨6361786315, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨15886527508, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨66945696148, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r8522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80425545490 185752092672 :=
  path (face J) hinv route14r8522 (by decide +kernel)

/-- Row (2,14), `t = 8523 + 19683z`: buyer `80434982674 + 185752092672z`. -/
def route14r8523 : Chain :=
  ⟨⟨80434982674, 185752092672⟩, 20,
    [⟨⟨33476775787, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨17874440587, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨47665174987, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨50215163698, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r8523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80434982674 185752092672 :=
  path (face J) hinv route14r8523 (by decide +kernel)

/-- Row (2,14), `t = 8780 + 19683z`: buyer `82860338962 + 185752092672z`. -/
def route14r8780 : Chain :=
  ⟨⟨82860338962, 185752092672⟩, 20,
    [⟨⟨51729301684, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨68972402251, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r8780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82860338962 185752092672 :=
  path (face J) hinv route14r8780 (by decide +kernel)

/-- Row (2,14), `t = 8852 + 19683z`: buyer `83539816210 + 185752092672z`. -/
def route14r8852 : Chain :=
  ⟨⟨83539816210, 185752092672⟩, 20,
    [⟨⟨69537994651, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r8852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83539816210 185752092672 :=
  path (face J) hinv route14r8852 (by decide +kernel)

/-- Row (2,14), `t = 8943 + 19683z`: buyer `84398599954 + 185752092672z`. -/
def route14r8943 : Chain :=
  ⟨⟨84398599954, 185752092672⟩, 20,
    [⟨⟨39517222834, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨19758611314, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨70252840603, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r8943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84398599954 185752092672 :=
  path (face J) hinv route14r8943 (by decide +kernel)

/-- Row (2,14), `t = 9125 + 19683z`: buyer `86116167442 + 185752092672z`. -/
def route14r9125 : Chain :=
  ⟨⟨86116167442, 185752092672⟩, 20,
    [⟨⟨71682532507, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86116167442 185752092672 :=
  path (face J) hinv route14r9125 (by decide +kernel)

/-- Row (2,14), `t = 9197 + 19683z`: buyer `86795644690 + 185752092672z`. -/
def route14r9197 : Chain :=
  ⟨⟨86795644690, 185752092672⟩, 20,
    [⟨⟨72248124907, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r9197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86795644690 185752092672 :=
  path (face J) hinv route14r9197 (by decide +kernel)

/-- Row (2,14), `t = 9212 + 19683z`: buyer `86937202450 + 185752092672z`. -/
def route14r9212 : Chain :=
  ⟨⟨86937202450, 185752092672⟩, 20,
    [⟨⟨30529387963, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨848038546, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨72365956660, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86937202450 185752092672 :=
  path (face J) hinv route14r9212 (by decide +kernel)

/-- Row (2,14), `t = 9288 + 19683z`: buyer `87654428434 + 185752092672z`. -/
def route14r9288 : Chain :=
  ⟨⟨87654428434, 185752092672⟩, 20,
    [⟨⟨72962970859, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87654428434 185752092672 :=
  path (face J) hinv route14r9288 (by decide +kernel)

/-- Row (2,14), `t = 9341 + 19683z`: buyer `88154599186 + 185752092672z`. -/
def route14r9341 : Chain :=
  ⟨⟨88154599186, 185752092672⟩, 20,
    [⟨⟨46435344427, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1146551698, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨73379309707, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r9341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88154599186 185752092672 :=
  path (face J) hinv route14r9341 (by decide +kernel)

/-- Row (2,14), `t = 9342 + 19683z`: buyer `88164036370 + 185752092672z`. -/
def route14r9342 : Chain :=
  ⟨⟨88164036370, 185752092672⟩, 20,
    [⟨⟨6973913035, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨6530669362, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨36693582580, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r9342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88164036370 185752092672 :=
  path (face J) hinv route14r9342 (by decide +kernel)

/-- Row (2,14), `t = 9350 + 19683z`: buyer `88239533842 + 185752092672z`. -/
def route14r9350 : Chain :=
  ⟨⟨88239533842, 185752092672⟩, 20,
    [⟨⟨74452106674, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨11620020916, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨121041883, 254803968⟩, false, 20, 20⟩,
     ⟨⟨36725004379, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r9350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88239533842 185752092672 :=
  path (face J) hinv route14r9350 (by decide +kernel)

/-- Row (2,14), `t = 9356 + 19683z`: buyer `88296156946 + 185752092672z`. -/
def route14r9356 : Chain :=
  ⟨⟨88296156946, 185752092672⟩, 20,
    [⟨⟨52323648562, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨86226715, 181398528⟩, false, 10, 10⟩,
     ⟨⟨10335535444, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨73497141460, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88296156946 185752092672 :=
  path (face J) hinv route14r9356 (by decide +kernel)

/-- Row (2,14), `t = 9379 + 19683z`: buyer `88513212178 + 185752092672z`. -/
def route14r9379 : Chain :=
  ⟨⟨88513212178, 185752092672⟩, 20,
    [⟨⟨73677816811, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88513212178 185752092672 :=
  path (face J) hinv route14r9379 (by decide +kernel)

/-- Row (2,14), `t = 9433 + 19683z`: buyer `89022820114 + 185752092672z`. -/
def route14r9433 : Chain :=
  ⟨⟨89022820114, 185752092672⟩, 20,
    [⟨⟨7041844171, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨9891424459, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨55576508347, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨8792377291, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨74102011147, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨37051005556, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r9433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89022820114 185752092672 :=
  path (face J) hinv route14r9433 (by decide +kernel)

/-- Row (2,14), `t = 9447 + 19683z`: buyer `89154940690 + 185752092672z`. -/
def route14r9447 : Chain :=
  ⟨⟨89154940690, 185752092672⟩, 20,
    [⟨⟨46962273268, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨4179137842, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨27829495243, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨74211987412, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89154940690 185752092672 :=
  path (face J) hinv route14r9447 (by decide +kernel)

/-- Row (2,14), `t = 9494 + 19683z`: buyer `89598488338 + 185752092672z`. -/
def route14r9494 : Chain :=
  ⟨⟨89598488338, 185752092672⟩, 20,
    [⟨⟨37290596779, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r9494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89598488338 185752092672 :=
  path (face J) hinv route14r9494 (by decide +kernel)

/-- Row (2,14), `t = 9576 + 19683z`: buyer `90372337426 + 185752092672z`. -/
def route14r9576 : Chain :=
  ⟨⟨90372337426, 185752092672⟩, 20,
    [⟨⟨2644640875, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨10578563506, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨75225340468, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90372337426 185752092672 :=
  path (face J) hinv route14r9576 (by decide +kernel)

/-- Row (2,14), `t = 9665 + 19683z`: buyer `91212246802 + 185752092672z`. -/
def route14r9665 : Chain :=
  ⟨⟨91212246802, 185752092672⟩, 20,
    [⟨⟨7215031243, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨42707517490, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2372639860, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨75924475732, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨56943356635, 115964116992⟩, true, 32, 32⟩], 20⟩

theorem row14r9665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91212246802 185752092672 :=
  path (face J) hinv route14r9665 (by decide +kernel)

/-- Row (2,14), `t = 9955 + 19683z`: buyer `93949030162 + 185752092672z`. -/
def route14r9955 : Chain :=
  ⟨⟨93949030162, 185752092672⟩, 20,
    [⟨⟨7431515083, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨10438781131, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨78202556020, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93949030162 185752092672 :=
  path (face J) hinv route14r9955 (by decide +kernel)

/-- Row (2,14), `t = 9959 + 19683z`: buyer `93986778898 + 185752092672z`. -/
def route14r9959 : Chain :=
  ⟨⟨93986778898, 185752092672⟩, 20,
    [⟨⟨88013225044, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨3667217707, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨78233977819, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r9959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93986778898 185752092672 :=
  path (face J) hinv route14r9959 (by decide +kernel)

/-- Row (2,14), `t = 10040 + 19683z`: buyer `94751190802 + 185752092672z`. -/
def route14r10040 : Chain :=
  ⟨⟨94751190802, 185752092672⟩, 20,
    [⟨⟨18716284603, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨39435134635, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r10040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94751190802 185752092672 :=
  path (face J) hinv route14r10040 (by decide +kernel)

/-- Row (2,14), `t = 10148 + 19683z`: buyer `95770406674 + 185752092672z`. -/
def route14r10148 : Chain :=
  ⟨⟨95770406674, 185752092672⟩, 20,
    [⟨⟨22420872523, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨11971300852, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨39859328971, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19929664468, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r10148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95770406674 185752092672 :=
  path (face J) hinv route14r10148 (by decide +kernel)

/-- Row (2,14), `t = 10304 + 19683z`: buyer `97242607378 + 185752092672z`. -/
def route14r10304 : Chain :=
  ⟨⟨97242607378, 185752092672⟩, 20,
    [⟨⟨34148295595, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨80944108084, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨80944108075, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r10304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97242607378 185752092672 :=
  path (face J) hinv route14r10304 (by decide +kernel)

/-- Row (2,14), `t = 10358 + 19683z`: buyer `97752215314 + 185752092672z`. -/
def route14r10358 : Chain :=
  ⟨⟨97752215314, 185752092672⟩, 20,
    [⟨⟨40684151179, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨54985621204, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨1072726642, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨40684151188, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r10358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97752215314 185752092672 :=
  path (face J) hinv route14r10358 (by decide +kernel)

/-- Row (2,14), `t = 10503 + 19683z`: buyer `99120606994 + 185752092672z`. -/
def route14r10503 : Chain :=
  ⟨⟨99120606994, 185752092672⟩, 20,
    [⟨⟨15470126740, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨41253671314, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r10503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99120606994 185752092672 :=
  path (face J) hinv route14r10503 (by decide +kernel)

/-- Row (2,14), `t = 10529 + 19683z`: buyer `99365973778 + 185752092672z`. -/
def route14r10529 : Chain :=
  ⟨⟨99365973778, 185752092672⟩, 20,
    [⟨⟨7860003787, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨8723487412, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15508422091, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨20677896082, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r10529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99365973778 185752092672 :=
  path (face J) hinv route14r10529 (by decide +kernel)

/-- Row (2,14), `t = 10587 + 19683z`: buyer `99913330450 + 185752092672z`. -/
def route14r10587 : Chain :=
  ⟨⟨99913330450, 185752092672⟩, 20,
    [⟨⟨7903300555, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨88811849332, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41583600235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨41583600244, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨28910107, 53747712⟩, false, 13, 13⟩,
     ⟨⟨26314622011, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r10587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99913330450 185752092672 :=
  path (face J) hinv route14r10587 (by decide +kernel)

/-- Row (2,14), `t = 10620 + 19683z`: buyer `100224757522 + 185752092672z`. -/
def route14r10620 : Chain :=
  ⟨⟨100224757522, 185752092672⟩, 20,
    [⟨⟨23463683515, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5214151828, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨23463683506, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨20856607570, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r10620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100224757522 185752092672 :=
  path (face J) hinv route14r10620 (by decide +kernel)

/-- Row (2,14), `t = 10685 + 19683z`: buyer `100838174482 + 185752092672z`. -/
def route14r10685 : Chain :=
  ⟨⟨100838174482, 185752092672⟩, 20,
    [⟨⟨85082209714, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨29877977620, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨41968517266, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23607290962, 43486543872⟩, false, 29, 29⟩], 20⟩

theorem row14r10685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100838174482 185752092672 :=
  path (face J) hinv route14r10685 (by decide +kernel)

/-- Row (2,14), `t = 10730 + 19683z`: buyer `101262847762 + 185752092672z`. -/
def route14r10730 : Chain :=
  ⟨⟨101262847762, 185752092672⟩, 20,
    [⟨⟨8010049483, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨45005710123, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨42720263956, 78364164096⟩, true, 14, 14⟩,
     ⟨⟨7902237106, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨42145264891, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r10730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101262847762 185752092672 :=
  path (face J) hinv route14r10730 (by decide +kernel)

/-- Row (2,14), `t = 10763 + 19683z`: buyer `101574274834 + 185752092672z`. -/
def route14r10763 : Chain :=
  ⟨⟨101574274834, 185752092672⟩, 20,
    [⟨⟨31706159860, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10568719954, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r10763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101574274834 185752092672 :=
  path (face J) hinv route14r10763 (by decide +kernel)

/-- Row (2,14), `t = 10971 + 19683z`: buyer `103537209106 + 185752092672z`. -/
def route14r10971 : Chain :=
  ⟨⟨103537209106, 185752092672⟩, 20,
    [⟨⟨6817264795, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨10772961652, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4039860619, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨86183693236, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r10971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103537209106 185752092672 :=
  path (face J) hinv route14r10971 (by decide +kernel)

/-- Row (2,14), `t = 10975 + 19683z`: buyer `103574957842 + 185752092672z`. -/
def route14r10975 : Chain :=
  ⟨⟨103574957842, 185752092672⟩, 20,
    [⟨⟨92066629195, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨86215115035, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r10975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103574957842 185752092672 :=
  path (face J) hinv route14r10975 (by decide +kernel)

/-- Row (2,14), `t = 10998 + 19683z`: buyer `103792013074 + 185752092672z`. -/
def route14r10998 : Chain :=
  ⟨⟨103792013074, 185752092672⟩, 20,
    [⟨⟨2278014004, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨43197895252, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨86395790386, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r10998_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103792013074 185752092672 :=
  path (face J) hinv route14r10998 (by decide +kernel)

/-- Row (2,14), `t = 11388 + 19683z`: buyer `107472514834 + 185752092672z`. -/
def route14r11388 : Chain :=
  ⟨⟨107472514834, 185752092672⟩, 20,
    [⟨⟨90679934386, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨89459415883, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5307284683, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨18870345586, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨89459415892, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107472514834 185752092672 :=
  path (face J) hinv route14r11388 (by decide +kernel)

/-- Row (2,14), `t = 11465 + 19683z`: buyer `108199178002 + 185752092672z`. -/
def route14r11465 : Chain :=
  ⟨⟨108199178002, 185752092672⟩, 20,
    [⟨⟨25330580308, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨45032142772, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r11465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108199178002 185752092672 :=
  path (face J) hinv route14r11465 (by decide +kernel)

/-- Row (2,14), `t = 11479 + 19683z`: buyer `108331298578 + 185752092672z`. -/
def route14r11479 : Chain :=
  ⟨⟨108331298578, 185752092672⟩, 20,
    [⟨⟨96294487627, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨105792283, 181398528⟩, false, 10, 10⟩,
     ⟨⟨25361510932, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨90174261844, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108331298578 185752092672 :=
  path (face J) hinv route14r11479 (by decide +kernel)

/-- Row (2,14), `t = 11519 + 19683z`: buyer `108708785938 + 185752092672z`. -/
def route14r11519 : Chain :=
  ⟨⟨108708785938, 185752092672⟩, 20,
    [⟨⟨8599034827, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨21473340436, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7157780146, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨45244239922, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r11519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108708785938 185752092672 :=
  path (face J) hinv route14r11519 (by decide +kernel)

/-- Row (2,14), `t = 11555 + 19683z`: buyer `109048524562 + 185752092672z`. -/
def route14r11555 : Chain :=
  ⟨⟨109048524562, 185752092672⟩, 20,
    [⟨⟨8625908683, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨7278110452, 12397455648⟩, false, 5, 5⟩,
     ⟨⟨76588264180, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨45385638004, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨90771276043, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109048524562 185752092672 :=
  path (face J) hinv route14r11555 (by decide +kernel)

/-- Row (2,14), `t = 11564 + 19683z`: buyer `109133459218 + 185752092672z`. -/
def route14r11564 : Chain :=
  ⟨⟨109133459218, 185752092672⟩, 20,
    [⟨⟨45420987547, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r11564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109133459218 185752092672 :=
  path (face J) hinv route14r11564 (by decide +kernel)

/-- Row (2,14), `t = 11580 + 19683z`: buyer `109284454162 + 185752092672z`. -/
def route14r11580 : Chain :=
  ⟨⟨109284454162, 185752092672⟩, 20,
    [⟨⟨8644571083, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨45483831154, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8528218354, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨102338620084, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r11580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109284454162 185752092672 :=
  path (face J) hinv route14r11580 (by decide +kernel)

/-- Row (2,14), `t = 11601 + 19683z`: buyer `109482635026 + 185752092672z`. -/
def route14r11601 : Chain :=
  ⟨⟨109482635026, 185752092672⟩, 20,
    [⟨⟨8660247499, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨91132626772, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨45566312788, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨45566312779, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨68349470059, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r11601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109482635026 185752092672 :=
  path (face J) hinv route14r11601 (by decide +kernel)

/-- Row (2,14), `t = 11646 + 19683z`: buyer `109907308306 + 185752092672z`. -/
def route14r11646 : Chain :=
  ⟨⟨109907308306, 185752092672⟩, 20,
    [⟨⟨10855042795, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨43420171186, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨91486121995, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109907308306 185752092672 :=
  path (face J) hinv route14r11646 (by decide +kernel)

/-- Row (2,14), `t = 11655 + 19683z`: buyer `109992242962 + 185752092672z`. -/
def route14r11655 : Chain :=
  ⟨⟨109992242962, 185752092672⟩, 20,
    [⟨⟨45778410523, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r11655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109992242962 185752092672 :=
  path (face J) hinv route14r11655 (by decide +kernel)

/-- Row (2,14), `t = 11661 + 19683z`: buyer `110048866066 + 185752092672z`. -/
def route14r11661 : Chain :=
  ⟨⟨110048866066, 185752092672⟩, 20,
    [⟨⟨103054447963, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨19322708914, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨91603953748, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110048866066 185752092672 :=
  path (face J) hinv route14r11661 (by decide +kernel)

/-- Row (2,14), `t = 11900 + 19683z`: buyer `112304353042 + 185752092672z`. -/
def route14r11900 : Chain :=
  ⟨⟨112304353042, 185752092672⟩, 20,
    [⟨⟨93481406299, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r11900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112304353042 185752092672 :=
  path (face J) hinv route14r11900 (by decide +kernel)

/-- Row (2,14), `t = 11991 + 19683z`: buyer `113163136786 + 185752092672z`. -/
def route14r11991 : Chain :=
  ⟨⟨113163136786, 185752092672⟩, 20,
    [⟨⟨8951380939, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨79478087860, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨32743963, 53747712⟩, false, 13, 13⟩,
     ⟨⟨94196252251, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r11991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113163136786 185752092672 :=
  path (face J) hinv route14r11991 (by decide +kernel)

/-- Row (2,14), `t = 12014 + 19683z`: buyer `113380192018 + 185752092672z`. -/
def route14r12014 : Chain :=
  ⟨⟨113380192018, 185752092672⟩, 20,
    [⟨⟨59722899499, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨23594231899, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r12014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113380192018 185752092672 :=
  path (face J) hinv route14r12014 (by decide +kernel)

/-- Row (2,14), `t = 12025 + 19683z`: buyer `113484001042 + 185752092672z`. -/
def route14r12025 : Chain :=
  ⟨⟨113484001042, 185752092672⟩, 20,
    [⟨⟨94463337547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨94463337394, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5604148171, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨33624889291, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨94463337556, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113484001042 185752092672 :=
  path (face J) hinv route14r12025 (by decide +kernel)

/-- Row (2,14), `t = 12072 + 19683z`: buyer `113927548690 + 185752092672z`. -/
def route14r12072 : Chain :=
  ⟨⟨113927548690, 185752092672⟩, 20,
    [⟨⟨106686611659, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨47416271851, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r12072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113927548690 185752092672 :=
  path (face J) hinv route14r12072 (by decide +kernel)

/-- Row (2,14), `t = 12082 + 19683z`: buyer `114021920530 + 185752092672z`. -/
def route14r12082 : Chain :=
  ⟨⟨114021920530, 185752092672⟩, 20,
    [⟨⟨94911098203, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114021920530 185752092672 :=
  path (face J) hinv route14r12082 (by decide +kernel)

/-- Row (2,14), `t = 12105 + 19683z`: buyer `114238975762 + 185752092672z`. -/
def route14r12105 : Chain :=
  ⟨⟨114238975762, 185752092672⟩, 20,
    [⟨⟨23772943387, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r12105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114238975762 185752092672 :=
  path (face J) hinv route14r12105 (by decide +kernel)

/-- Row (2,14), `t = 12173 + 19683z`: buyer `114880704274 + 185752092672z`. -/
def route14r12173 : Chain :=
  ⟨⟨114880704274, 185752092672⟩, 20,
    [⟨⟨95625944155, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨23906485972, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨22692484756, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨20171097595, 32614907904⟩, false, 27, 27⟩], 20⟩

theorem row14r12173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114880704274 185752092672 :=
  path (face J) hinv route14r12173 (by decide +kernel)

/-- Row (2,14), `t = 12180 + 19683z`: buyer `114946764562 + 185752092672z`. -/
def route14r12180 : Chain :=
  ⟨⟨114946764562, 185752092672⟩, 20,
    [⟨⟨22705533739, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8970087403, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨14368345588, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨23920233076, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r12180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114946764562 185752092672 :=
  path (face J) hinv route14r12180 (by decide +kernel)

/-- Row (2,14), `t = 12245 + 19683z`: buyer `115560181522 + 185752092672z`. -/
def route14r12245 : Chain :=
  ⟨⟨115560181522, 185752092672⟩, 20,
    [⟨⟨96191536555, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115560181522 185752092672 :=
  path (face J) hinv route14r12245 (by decide +kernel)

/-- Row (2,14), `t = 12271 + 19683z`: buyer `115805548306 + 185752092672z`. -/
def route14r12271 : Chain :=
  ⟨⟨115805548306, 185752092672⟩, 20,
    [⟨⟨102938265163, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨48197888722, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2259275995, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨24098944564, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r12271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115805548306 185752092672 :=
  path (face J) hinv route14r12271 (by decide +kernel)

/-- Row (2,14), `t = 12299 + 19683z`: buyer `116069789458 + 185752092672z`. -/
def route14r12299 : Chain :=
  ⟨⟨116069789458, 185752092672⟩, 20,
    [⟨⟨68782097458, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1509620779, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨10189940500, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨48307865428, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r12299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116069789458 185752092672 :=
  path (face J) hinv route14r12299 (by decide +kernel)

/-- Row (2,14), `t = 12404 + 19683z`: buyer `117060693778 + 185752092672z`. -/
def route14r12404 : Chain :=
  ⟨⟨117060693778, 185752092672⟩, 20,
    [⟨⟨61661600011, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨160577083, 254803968⟩, true, 20, 20⟩,
     ⟨⟨97440553108, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117060693778 185752092672 :=
  path (face J) hinv route14r12404 (by decide +kernel)

/-- Row (2,14), `t = 12470 + 19683z`: buyer `117683547922 + 185752092672z`. -/
def route14r12470 : Chain :=
  ⟨⟨117683547922, 185752092672⟩, 20,
    [⟨⟨23246132923, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2295914347, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨110203889428, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨24489753202, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r12470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117683547922 185752092672 :=
  path (face J) hinv route14r12470 (by decide +kernel)

/-- Row (2,14), `t = 12662 + 19683z`: buyer `119495487250 + 185752092672z`. -/
def route14r12662 : Chain :=
  ⟨⟨119495487250, 185752092672⟩, 20,
    [⟨⟨100824317362, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨27975166651, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨31472062507, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨14936935924, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨99467259211, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119495487250 185752092672 :=
  path (face J) hinv route14r12662 (by decide +kernel)

/-- Row (2,14), `t = 12753 + 19683z`: buyer `120354270994 + 185752092672z`. -/
def route14r12753 : Chain :=
  ⟨⟨120354270994, 185752092672⟩, 20,
    [⟨⟨57121265332, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨75136578868, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨100182105163, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120354270994 185752092672 :=
  path (face J) hinv route14r12753 (by decide +kernel)

/-- Row (2,14), `t = 12815 + 19683z`: buyer `120939376402 + 185752092672z`. -/
def route14r12815 : Chain :=
  ⟨⟨120939376402, 185752092672⟩, 20,
    [⟨⟨9566493643, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨50334571540, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨50334571531, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r12815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120939376402 185752092672 :=
  path (face J) hinv route14r12815 (by decide +kernel)

/-- Row (2,14), `t = 12848 + 19683z`: buyer `121250803474 + 185752092672z`. -/
def route14r12848 : Chain :=
  ⟨⟨121250803474, 185752092672⟩, 20,
    [⟨⟨47901551986, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨25232093227, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨100928372914, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121250803474 185752092672 :=
  path (face J) hinv route14r12848 (by decide +kernel)

/-- Row (2,14), `t = 12912 + 19683z`: buyer `121854783250 + 185752092672z`. -/
def route14r12912 : Chain :=
  ⟨⟨121854783250, 185752092672⟩, 20,
    [⟨⟨9638903755, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨48140161300, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9509167675, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨101431121716, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r12912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121854783250 185752092672 :=
  path (face J) hinv route14r12912 (by decide +kernel)

/-- Row (2,14), `t = 12916 + 19683z`: buyer `121892531986 + 185752092672z`. -/
def route14r12916 : Chain :=
  ⟨⟨121892531986, 185752092672⟩, 20,
    [⟨⟨12682817938, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨114145361236, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨114145361227, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨101462543515, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r12916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121892531986 185752092672 :=
  path (face J) hinv route14r12916 (by decide +kernel)

/-- Row (2,14), `t = 12997 + 19683z`: buyer `122656943890 + 185752092672z`. -/
def route14r12997 : Chain :=
  ⟨⟨122656943890, 185752092672⟩, 20,
    [⟨⟨9702355915, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨13628549323, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨15332117995, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨61328471986, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨51049417483, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨43072946002, 65229815808⟩, false, 28, 28⟩], 20⟩

theorem row14r12997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122656943890 185752092672 :=
  path (face J) hinv route14r12997 (by decide +kernel)

/-- Row (2,14), `t = 13007 + 19683z`: buyer `122751315730 + 185752092672z`. -/
def route14r13007 : Chain :=
  ⟨⟨122751315730, 185752092672⟩, 20,
    [⟨⟨12123586738, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨102177389467, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r13007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122751315730 185752092672 :=
  path (face J) hinv route14r13007 (by decide +kernel)

/-- Row (2,14), `t = 13329 + 19683z`: buyer `125790088978 + 185752092672z`. -/
def route14r13329 : Chain :=
  ⟨⟨125790088978, 185752092672⟩, 20,
    [⟨⟨117795199915, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨22086599986, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨15723761140, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨104706844372, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r13329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125790088978 185752092672 :=
  path (face J) hinv route14r13329 (by decide +kernel)

/-- Row (2,14), `t = 13406 + 19683z`: buyer `126516752146 + 185752092672z`. -/
def route14r13406 : Chain :=
  ⟨⟨126516752146, 185752092672⟩, 20,
    [⟨⟨16660642258, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨18743222548, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨52655857012, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r13406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126516752146 185752092672 :=
  path (face J) hinv route14r13406 (by decide +kernel)

/-- Row (2,14), `t = 13460 + 19683z`: buyer `127026360082 + 185752092672z`. -/
def route14r13460 : Chain :=
  ⟨⟨127026360082, 185752092672⟩, 20,
    [⟨⟨75274880050, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3717278002, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨18818720020, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨52867954162, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r13460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127026360082 185752092672 :=
  path (face J) hinv route14r13460 (by decide +kernel)

/-- Row (2,14), `t = 13503 + 19683z`: buyer `127432158994 + 185752092672z`. -/
def route14r13503 : Chain :=
  ⟨⟨127432158994, 185752092672⟩, 20,
    [⟨⟨106073692660, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨33562379323, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r13503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127432158994 185752092672 :=
  path (face J) hinv route14r13503 (by decide +kernel)

/-- Row (2,14), `t = 13505 + 19683z`: buyer `127451033362 + 185752092672z`. -/
def route14r13505 : Chain :=
  ⟨⟨127451033362, 185752092672⟩, 20,
    [⟨⟨53044701787, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r13505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127451033362 185752092672 :=
  path (face J) hinv route14r13505 (by decide +kernel)

/-- Row (2,14), `t = 13733 + 19683z`: buyer `129602711314 + 185752092672z`. -/
def route14r13733 : Chain :=
  ⟨⟨129602711314, 185752092672⟩, 20,
    [⟨⟨109352287666, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨13485055771, 19327352832⟩, true, 31, 31⟩], 20⟩

theorem row14r13733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129602711314 185752092672 :=
  path (face J) hinv route14r13733 (by decide +kernel)

/-- Row (2,14), `t = 13883 + 19683z`: buyer `131018288914 + 185752092672z`. -/
def route14r13883 : Chain :=
  ⟨⟨131018288914, 185752092672⟩, 20,
    [⟨⟨10363751371, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨20448518194, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨13632345460, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r13883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131018288914 185752092672 :=
  path (face J) hinv route14r13883 (by decide +kernel)

/-- Row (2,14), `t = 13922 + 19683z`: buyer `131386339090 + 185752092672z`. -/
def route14r13922 : Chain :=
  ⟨⟨131386339090, 185752092672⟩, 20,
    [⟨⟨10392864715, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨54682563124, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2162738098, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨54682563115, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r13922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131386339090 185752092672 :=
  path (face J) hinv route14r13922 (by decide +kernel)

/-- Row (2,14), `t = 13923 + 19683z`: buyer `131395776274 + 185752092672z`. -/
def route14r13923 : Chain :=
  ⟨⟨131395776274, 185752092672⟩, 20,
    [⟨⟨10393611211, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨54686490859, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨77864163787, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨61522302196, 86973087744⟩, false, 30, 30⟩], 20⟩

theorem row14r13923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131395776274 185752092672 :=
  path (face J) hinv route14r13923 (by decide +kernel)

/-- Row (2,14), `t = 14030 + 19683z`: buyer `132405554962 + 185752092672z`. -/
def route14r14030 : Chain :=
  ⟨⟨132405554962, 185752092672⟩, 20,
    [⟨⟨10473486283, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨26154183700, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2583129259, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨27553378708, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r14030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132405554962 185752092672 :=
  path (face J) hinv route14r14030 (by decide +kernel)

/-- Row (2,14), `t = 14046 + 19683z`: buyer `132556549906 + 185752092672z`. -/
def route14r14046 : Chain :=
  ⟨⟨132556549906, 185752092672⟩, 20,
    [⟨⟨27584800507, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨41377200562, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨55169601067, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨110339202034, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r14046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132556549906 185752092672 :=
  path (face J) hinv route14r14046 (by decide +kernel)

/-- Row (2,14), `t = 14057 + 19683z`: buyer `132660358930 + 185752092672z`. -/
def route14r14057 : Chain :=
  ⟨⟨132660358930, 185752092672⟩, 20,
    [⟨⟨110425611979, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r14057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132660358930 185752092672 :=
  path (face J) hinv route14r14057 (by decide +kernel)

/-- Row (2,14), `t = 14121 + 19683z`: buyer `133264338706 + 185752092672z`. -/
def route14r14121 : Chain :=
  ⟨⟨133264338706, 185752092672⟩, 20,
    [⟨⟨112441785778, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨31198601467, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨110928360916, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1949912596, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨7799650516, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨27732090196, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r14121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133264338706 185752092672 :=
  path (face J) hinv route14r14121 (by decide +kernel)

/-- Row (2,14), `t = 14157 + 19683z`: buyer `133604077330 + 185752092672z`. -/
def route14r14157 : Chain :=
  ⟨⟨133604077330, 185752092672⟩, 20,
    [⟨⟨13195464427, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨55605578491, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r14157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133604077330 185752092672 :=
  path (face J) hinv route14r14157 (by decide +kernel)

/-- Row (2,14), `t = 14232 + 19683z`: buyer `134311866130 + 185752092672z`. -/
def route14r14232 : Chain :=
  ⟨⟨134311866130, 185752092672⟩, 20,
    [⟨⟨111800315755, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨35374318642, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨111800314891, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨35374318651, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r14232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134311866130 185752092672 :=
  path (face J) hinv route14r14232 (by decide +kernel)

/-- Row (2,14), `t = 14345 + 19683z`: buyer `135378267922 + 185752092672z`. -/
def route14r14345 : Chain :=
  ⟨⟨135378267922, 185752092672⟩, 20,
    [⟨⟨114225413554, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨112687981579, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨112687981588, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r14345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135378267922 185752092672 :=
  path (face J) hinv route14r14345 (by decide +kernel)

/-- Row (2,14), `t = 14369 + 19683z`: buyer `135604760338 + 185752092672z`. -/
def route14r14369 : Chain :=
  ⟨⟨135604760338, 185752092672⟩, 20,
    [⟨⟨56438256187, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14109564043, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨23809889332, 32614907904⟩, false, 27, 27⟩], 20⟩

theorem row14r14369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135604760338 185752092672 :=
  path (face J) hinv route14r14369 (by decide +kernel)

/-- Row (2,14), `t = 14502 + 19683z`: buyer `136859905810 + 185752092672z`. -/
def route14r14502 : Chain :=
  ⟨⟨136859905810, 185752092672⟩, 20,
    [⟨⟨10825832395, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨28480321810, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r14502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136859905810 185752092672 :=
  path (face J) hinv route14r14502 (by decide +kernel)

/-- Row (2,14), `t = 14567 + 19683z`: buyer `137473322770 + 185752092672z`. -/
def route14r14567 : Chain :=
  ⟨⟨137473322770, 185752092672⟩, 20,
    [⟨⟨81465672754, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨14303986354, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20366418196, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨57215945746, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r14567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137473322770 185752092672 :=
  path (face J) hinv route14r14567 (by decide +kernel)

/-- Row (2,14), `t = 14603 + 19683z`: buyer `137813061394 + 185752092672z`. -/
def route14r14603 : Chain :=
  ⟨⟨137813061394, 185752092672⟩, 20,
    [⟨⟨116279770546, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨48395258866, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨114714687691, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r14603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137813061394 185752092672 :=
  path (face J) hinv route14r14603 (by decide +kernel)

/-- Row (2,14), `t = 14606 + 19683z`: buyer `137841372946 + 185752092672z`. -/
def route14r14606 : Chain :=
  ⟨⟨137841372946, 185752092672⟩, 20,
    [⟨⟨116303658418, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨28684563508, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨72607801492, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨43026845266, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r14606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137841372946 185752092672 :=
  path (face J) hinv route14r14606 (by decide +kernel)

/-- Row (2,14), `t = 14774 + 19683z`: buyer `139426819858 + 185752092672z`. -/
def route14r14774 : Chain :=
  ⟨⟨139426819858, 185752092672⟩, 20,
    [⟨⟨11028879307, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨73442933938, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨3872967220, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨7253623090, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨29014492411, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r14774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139426819858 185752092672 :=
  path (face J) hinv route14r14774 (by decide +kernel)

/-- Row (2,14), `t = 14840 + 19683z`: buyer `140049674002 + 185752092672z`. -/
def route14r14840 : Chain :=
  ⟨⟨140049674002, 185752092672⟩, 20,
    [⟨⟨21858080500, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7286026834, 9663676416⟩, false, 30, 30⟩], 20⟩

theorem row14r14840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140049674002 185752092672 :=
  path (face J) hinv route14r14840 (by decide +kernel)

/-- Row (2,14), `t = 14879 + 19683z`: buyer `140417724178 + 185752092672z`. -/
def route14r14879 : Chain :=
  ⟨⟨140417724178, 185752092672⟩, 20,
    [⟨⟨118477454770, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨29220697972, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨131493140884, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r14879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140417724178 185752092672 :=
  path (face J) hinv route14r14879 (by decide +kernel)

/-- Row (2,14), `t = 14880 + 19683z`: buyer `140427161362 + 185752092672z`. -/
def route14r14880 : Chain :=
  ⟨⟨140427161362, 185752092672⟩, 20,
    [⟨⟨73969862770, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨29222661835, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨116890647346, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r14880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140427161362 185752092672 :=
  path (face J) hinv route14r14880 (by decide +kernel)

/-- Row (2,14), `t = 14944 + 19683z`: buyer `141031141138 + 185752092672z`. -/
def route14r14944 : Chain :=
  ⟨⟨141031141138, 185752092672⟩, 20,
    [⟨⟨22011261778, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨117393396148, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r14944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141031141138 185752092672 :=
  path (face J) hinv route14r14944 (by decide +kernel)

/-- Row (2,14), `t = 15084 + 19683z`: buyer `142352346898 + 185752092672z`. -/
def route14r15084 : Chain :=
  ⟨⟨142352346898, 185752092672⟩, 20,
    [⟨⟨118493159131, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨88869869362, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r15084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142352346898 185752092672 :=
  path (face J) hinv route14r15084 (by decide +kernel)

/-- Row (2,14), `t = 15126 + 19683z`: buyer `142748708626 + 185752092672z`. -/
def route14r15126 : Chain :=
  ⟨⟨142748708626, 185752092672⟩, 20,
    [⟨⟨11291645899, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨100256980555, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨118823088052, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r15126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142748708626 185752092672 :=
  path (face J) hinv route14r15126 (by decide +kernel)

/-- Row (2,14), `t = 15164 + 19683z`: buyer `143107321618 + 185752092672z`. -/
def route14r15164 : Chain :=
  ⟨⟨143107321618, 185752092672⟩, 20,
    [⟨⟨11320012747, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨28268112916, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨44670598066, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨119121595147, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r15164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143107321618 185752092672 :=
  path (face J) hinv route14r15164 (by decide +kernel)

/-- Row (2,14), `t = 15293 + 19683z`: buyer `144324718354 + 185752092672z`. -/
def route14r15293 : Chain :=
  ⟨⟨144324718354, 185752092672⟩, 20,
    [⟨⟨11416310731, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨64144319275, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨60886990612, 78364164096⟩, true, 14, 14⟩,
     ⟨⟨12670482763, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨120134948203, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r15293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144324718354 185752092672 :=
  path (face J) hinv route14r15293 (by decide +kernel)

/-- Row (2,14), `t = 15347 + 19683z`: buyer `144834326290 + 185752092672z`. -/
def route14r15347 : Chain :=
  ⟨⟨144834326290, 185752092672⟩, 20,
    [⟨⟨60279571243, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨81469308628, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨38145666196, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨60279571252, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r15347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144834326290 185752092672 :=
  path (face J) hinv route14r15347 (by decide +kernel)

/-- Row (2,14), `t = 15416 + 19683z`: buyer `145485491986 + 185752092672z`. -/
def route14r15416 : Chain :=
  ⟨⟨145485491986, 185752092672⟩, 20,
    [⟨⟨76634333227, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨142075675, 181398528⟩, false, 10, 10⟩,
     ⟨⟨60550583851, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨136238814811, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨60550584274, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r15416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145485491986 185752092672 :=
  path (face J) hinv route14r15416 (by decide +kernel)

/-- Row (2,14), `t = 15490 + 19683z`: buyer `146183843602 + 185752092672z`. -/
def route14r15490 : Chain :=
  ⟨⟨146183843602, 185752092672⟩, 20,
    [⟨⟨43313731444, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨136892780875, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨121682471860, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r15490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146183843602 185752092672 :=
  path (face J) hinv route14r15490 (by decide +kernel)

/-- Row (2,14), `t = 15537 + 19683z`: buyer `146627391250 + 185752092672z`. -/
def route14r15537 : Chain :=
  ⟨⟨146627391250, 185752092672⟩, 20,
    [⟨⟨115853741236, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨32583864754, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨34327034290, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨61025839003, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r15537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146627391250 185752092672 :=
  path (face J) hinv route14r15537 (by decide +kernel)

/-- Row (2,14), `t = 15782 + 19683z`: buyer `148939501330 + 185752092672z`. -/
def route14r15782 : Chain :=
  ⟨⟨148939501330, 185752092672⟩, 20,
    [⟨⟨88260445234, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨123976263259, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r15782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148939501330 185752092672 :=
  path (face J) hinv route14r15782 (by decide +kernel)

/-- Row (2,14), `t = 15818 + 19683z`: buyer `149279239954 + 185752092672z`. -/
def route14r15818 : Chain :=
  ⟨⟨149279239954, 185752092672⟩, 20,
    [⟨⟨11808221131, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨62129529748, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1382215186, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨8736965083, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨26210895355, 32614907904⟩, false, 27, 27⟩], 20⟩

theorem row14r15818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149279239954 185752092672 :=
  path (face J) hinv route14r15818 (by decide +kernel)

/-- Row (2,14), `t = 15896 + 19683z`: buyer `150015340306 + 185752092672z`. -/
def route14r15896 : Chain :=
  ⟨⟨150015340306, 185752092672⟩, 20,
    [⟨⟨126575443378, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨44448989716, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨124871784562, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r15896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150015340306 185752092672 :=
  path (face J) hinv route14r15896 (by decide +kernel)

/-- Row (2,14), `t = 16127 + 19683z`: buyer `152195329810 + 185752092672z`. -/
def route14r16127 : Chain :=
  ⟨⟨152195329810, 185752092672⟩, 20,
    [⟨⟨40084366699, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7917899563, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨126686393515, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152195329810 185752092672 :=
  path (face J) hinv route14r16127 (by decide +kernel)

/-- Row (2,14), `t = 16136 + 19683z`: buyer `152280264466 + 185752092672z`. -/
def route14r16136 : Chain :=
  ⟨⟨152280264466, 185752092672⟩, 20,
    [⟨⟨53475648427, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨63378546283, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r16136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152280264466 185752092672 :=
  path (face J) hinv route14r16136 (by decide +kernel)

/-- Row (2,14), `t = 16181 + 19683z`: buyer `152704937746 + 185752092672z`. -/
def route14r16181 : Chain :=
  ⟨⟨152704937746, 185752092672⟩, 20,
    [⟨⟨12079199179, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨95332940875, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨15888823435, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨63555293908, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r16181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152704937746 185752092672 :=
  path (face J) hinv route14r16181 (by decide +kernel)

/-- Row (2,14), `t = 16218 + 19683z`: buyer `153054113554 + 185752092672z`. -/
def route14r16218 : Chain :=
  ⟨⟨153054113554, 185752092672⟩, 20,
    [⟨⟨5971933099, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3779113915, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨127401239467, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153054113554 185752092672 :=
  path (face J) hinv route14r16218 (by decide +kernel)

/-- Row (2,14), `t = 16244 + 19683z`: buyer `153299480338 + 185752092672z`. -/
def route14r16244 : Chain :=
  ⟨⟨153299480338, 185752092672⟩, 20,
    [⟨⟨129346436530, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨17944520788, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨157715515, 191102976⟩, false, 18, 18⟩,
     ⟨⟨31901370292, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r16244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153299480338 185752092672 :=
  path (face J) hinv route14r16244 (by decide +kernel)

/-- Row (2,14), `t = 16272 + 19683z`: buyer `153563721490 + 185752092672z`. -/
def route14r16272 : Chain :=
  ⟨⟨153563721490, 185752092672⟩, 20,
    [⟨⟨12147130315, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨40444766164, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨26963177428, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨63912716884, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r16272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153563721490 185752092672 :=
  path (face J) hinv route14r16272 (by decide +kernel)

/-- Row (2,14), `t = 16286 + 19683z`: buyer `153695842066 + 185752092672z`. -/
def route14r16286 : Chain :=
  ⟨⟨153695842066, 185752092672⟩, 20,
    [⟨⟨53972751115, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨95951557522, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨7995963124, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨127935410068, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153695842066 185752092672 :=
  path (face J) hinv route14r16286 (by decide +kernel)

/-- Row (2,14), `t = 16352 + 19683z`: buyer `154318696210 + 185752092672z`. -/
def route14r16352 : Chain :=
  ⟨⟨154318696210, 185752092672⟩, 20,
    [⟨⟨12206849995, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨32113467451, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨32113467442, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r16352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154318696210 185752092672 :=
  path (face J) hinv route14r16352 (by decide +kernel)

/-- Row (2,14), `t = 16469 + 19683z`: buyer `155422846738 + 185752092672z`. -/
def route14r16469 : Chain :=
  ⟨⟨155422846738, 185752092672⟩, 20,
    [⟨⟨12294190027, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨129372957451, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨97029718066, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r16469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155422846738 185752092672 :=
  path (face J) hinv route14r16469 (by decide +kernel)

/-- Row (2,14), `t = 16508 + 19683z`: buyer `155790896914 + 185752092672z`. -/
def route14r16508 : Chain :=
  ⟨⟨155790896914, 185752092672⟩, 20,
    [⟨⟨12323303371, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨23080132882, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨12157436251, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨48629745010, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨64839659986, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r16508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155790896914 185752092672 :=
  path (face J) hinv route14r16508 (by decide +kernel)

/-- Row (2,14), `t = 16553 + 19683z`: buyer `156215570194 + 185752092672z`. -/
def route14r16553 : Chain :=
  ⟨⟨156215570194, 185752092672⟩, 20,
    [⟨⟨12356895691, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨69429142315, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨73143458578, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨65016407611, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r16553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156215570194 185752092672 :=
  path (face J) hinv route14r16553 (by decide +kernel)

/-- Row (2,14), `t = 16635 + 19683z`: buyer `156989419282 + 185752092672z`. -/
def route14r16635 : Chain :=
  ⟨⟨156989419282, 185752092672⟩, 20,
    [⟨⟨82694015092, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨130676962123, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156989419282 185752092672 :=
  path (face J) hinv route14r16635 (by decide +kernel)

/-- Row (2,14), `t = 16726 + 19683z`: buyer `157848203026 + 185752092672z`. -/
def route14r16726 : Chain :=
  ⟨⟨157848203026, 185752092672⟩, 20,
    [⟨⟨18476973010, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨131391808075, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157848203026 185752092672 :=
  path (face J) hinv route14r16726 (by decide +kernel)

/-- Row (2,14), `t = 16730 + 19683z`: buyer `157885951762 + 185752092672z`. -/
def route14r16730 : Chain :=
  ⟨⟨157885951762, 185752092672⟩, 20,
    [⟨⟨32855807467, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r16730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157885951762 185752092672 :=
  path (face J) hinv route14r16730 (by decide +kernel)

/-- Row (2,14), `t = 16821 + 19683z`: buyer `158744735506 + 185752092672z`. -/
def route14r16821 : Chain :=
  ⟨⟨158744735506, 185752092672⟩, 20,
    [⟨⟨94070954386, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨18581916916, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨132138075826, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158744735506 185752092672 :=
  path (face J) hinv route14r16821 (by decide +kernel)

/-- Row (2,14), `t = 16961 + 19683z`: buyer `160065941266 + 185752092672z`. -/
def route14r16961 : Chain :=
  ⟨⟨160065941266, 185752092672⟩, 20,
    [⟨⟨133237838827, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r16961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160065941266 185752092672 :=
  path (face J) hinv route14r16961 (by decide +kernel)

/-- Row (2,14), `t = 16980 + 19683z`: buyer `160245247762 + 185752092672z`. -/
def route14r16980 : Chain :=
  ⟨⟨160245247762, 185752092672⟩, 20,
    [⟨⟨133387092379, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r16980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160245247762 185752092672 :=
  path (face J) hinv route14r16980 (by decide +kernel)

/-- Row (2,14), `t = 17234 + 19683z`: buyer `162642292498 + 185752092672z`. -/
def route14r17234 : Chain :=
  ⟨⟨162642292498, 185752092672⟩, 20,
    [⟨⟨135382376683, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r17234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162642292498 185752092672 :=
  path (face J) hinv route14r17234 (by decide +kernel)

/-- Row (2,14), `t = 17246 + 19683z`: buyer `162755538706 + 185752092672z`. -/
def route14r17246 : Chain :=
  ⟨⟨162755538706, 185752092672⟩, 20,
    [⟨⟨42865656283, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨16934580244, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33869160523, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨38102805586, 43486543872⟩, false, 29, 29⟩], 20⟩

theorem row14r17246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162755538706 185752092672 :=
  path (face J) hinv route14r17246 (by decide +kernel)

/-- Row (2,14), `t = 17288 + 19683z`: buyer `163151900434 + 185752092672z`. -/
def route14r17288 : Chain :=
  ⟨⟨163151900434, 185752092672⟩, 20,
    [⟨⟨12905570251, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨135806571019, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7161674644, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨67903285492, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r17288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163151900434 185752092672 :=
  path (face J) hinv route14r17288 (by decide +kernel)

/-- Row (2,14), `t = 17342 + 19683z`: buyer `163661508370 + 185752092672z`. -/
def route14r17342 : Chain :=
  ⟨⟨163661508370, 185752092672⟩, 20,
    [⟨⟨43104265579, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨17028845659, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16164099595, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨68115382642, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r17342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163661508370 185752092672 :=
  path (face J) hinv route14r17342 (by decide +kernel)

/-- Row (2,14), `t = 17387 + 19683z`: buyer `164086181650 + 185752092672z`. -/
def route14r17387 : Chain :=
  ⟨⟨164086181650, 185752092672⟩, 20,
    [⟨⟨76828646548, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨68292130267, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r17387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164086181650 185752092672 :=
  path (face J) hinv route14r17387 (by decide +kernel)

/-- Row (2,14), `t = 17393 + 19683z`: buyer `164142804754 + 185752092672z`. -/
def route14r17393 : Chain :=
  ⟨⟨164142804754, 185752092672⟩, 20,
    [⟨⟨43231026763, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨20517850612, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨7205171131, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨136631393236, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r17393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164142804754 185752092672 :=
  path (face J) hinv route14r17393 (by decide +kernel)

/-- Row (2,14), `t = 17433 + 19683z`: buyer `164520292114 + 185752092672z`. -/
def route14r17433 : Chain :=
  ⟨⟨164520292114, 185752092672⟩, 20,
    [⟨⟨17118201403, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨68472805618, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r17433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164520292114 185752092672 :=
  path (face J) hinv route14r17433 (by decide +kernel)

/-- Row (2,14), `t = 17478 + 19683z`: buyer `164944965394 + 185752092672z`. -/
def route14r17478 : Chain :=
  ⟨⟨164944965394, 185752092672⟩, 20,
    [⟨⟨16290860779, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨68649553243, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r17478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164944965394 185752092672 :=
  path (face J) hinv route14r17478 (by decide +kernel)

/-- Row (2,14), `t = 17549 + 19683z`: buyer `165615005458 + 185752092672z`. -/
def route14r17549 : Chain :=
  ⟨⟨165615005458, 185752092672⟩, 20,
    [⟨⟨13100405707, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨87237533755, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨19386118612, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨68928421780, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨34464210859, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r17549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165615005458 185752092672 :=
  path (face J) hinv route14r17549 (by decide +kernel)

/-- Row (2,14), `t = 17765 + 19683z`: buyer `167653437202 + 185752092672z`. -/
def route14r17765 : Chain :=
  ⟨⟨167653437202, 185752092672⟩, 20,
    [⟨⟨13261648843, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨139553620660, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26166303883, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨153318187, 169869312⟩, true, 21, 21⟩,
     ⟨⟨17444202580, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r17765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167653437202 185752092672 :=
  path (face J) hinv route14r17765 (by decide +kernel)

/-- Row (2,14), `t = 17810 + 19683z`: buyer `168078110482 + 185752092672z`. -/
def route14r17810 : Chain :=
  ⟨⟨168078110482, 185752092672⟩, 20,
    [⟨⟨141815905714, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨139907115892, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2766717874, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨52465168459, 57982058496⟩, false, 31, 31⟩], 20⟩

theorem row14r17810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168078110482 185752092672 :=
  path (face J) hinv route14r17810 (by decide +kernel)

/-- Row (2,14), `t = 17837 + 19683z`: buyer `168332914450 + 185752092672z`. -/
def route14r17837 : Chain :=
  ⟨⟨168332914450, 185752092672⟩, 20,
    [⟨⟨35029803259, 38654705664⟩, true, 32, 32⟩], 20⟩

theorem row14r17837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168332914450 185752092672 :=
  path (face J) hinv route14r17837 (by decide +kernel)

/-- Row (2,14), `t = 17856 + 19683z`: buyer `168512220946 + 185752092672z`. -/
def route14r17856 : Chain :=
  ⟨⟨168512220946, 185752092672⟩, 20,
    [⟨⟨78901012459, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨547923691, 603979776⟩, false, 26, 26⟩,
     ⟨⟨130024882, 143327232⟩, false, 16, 16⟩,
     ⟨⟨17533558324, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r17856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168512220946 185752092672 :=
  path (face J) hinv route14r17856 (by decide +kernel)

/-- Row (2,14), `t = 17909 + 19683z`: buyer `169012391698 + 185752092672z`. -/
def route14r17909 : Chain :=
  ⟨⟨169012391698, 185752092672⟩, 20,
    [⟨⟨13369144267, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨140684805460, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨412162516, 452984832⟩, false, 24, 24⟩,
     ⟨⟨118702804402, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨39567601531, 43486543872⟩, false, 29, 29⟩], 20⟩

theorem row14r17909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169012391698 185752092672 :=
  path (face J) hinv route14r17909 (by decide +kernel)

/-- Row (2,14), `t = 18122 + 19683z`: buyer `171022511890 + 185752092672z`. -/
def route14r18122 : Chain :=
  ⟨⟨171022511890, 185752092672⟩, 20,
    [⟨⟨40038192082, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4448687986, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨71179008148, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r18122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171022511890 185752092672 :=
  path (face J) hinv route14r18122 (by decide +kernel)

/-- Row (2,14), `t = 18141 + 19683z`: buyer `171201818386 + 185752092672z`. -/
def route14r18141 : Chain :=
  ⟨⟨171201818386, 185752092672⟩, 20,
    [⟨⟨35626817458, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨33025042, 35831808⟩, false, 14, 14⟩,
     ⟨⟨15030063604, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨160320678580, 173946175488⟩, false, 31, 31⟩], 20⟩

theorem row14r18141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171201818386 185752092672 :=
  path (face J) hinv route14r18141 (by decide +kernel)

/-- Row (2,14), `t = 18162 + 19683z`: buyer `171399999250 + 185752092672z`. -/
def route14r18162 : Chain :=
  ⟨⟨171399999250, 185752092672⟩, 20,
    [⟨⟨13558007755, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨17834029291, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨40126565908, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨120379697812, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨33856789780, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨107004175723, 115964116992⟩, false, 32, 32⟩], 20⟩

theorem row14r18162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171399999250 185752092672 :=
  path (face J) hinv route14r18162 (by decide +kernel)

/-- Row (2,14), `t = 18449 + 19683z`: buyer `174108471058 + 185752092672z`. -/
def route14r18449 : Chain :=
  ⟨⟨174108471058, 185752092672⟩, 20,
    [⟨⟨27173765332, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6793441300, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨11463932251, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨72463374226, 77309411328⟩, false, 33, 33⟩], 20⟩

theorem row14r18449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174108471058 185752092672 :=
  path (face J) hinv route14r18449 (by decide +kernel)

/-- Row (2,14), `t = 18485 + 19683z`: buyer `174448209682 + 185752092672z`. -/
def route14r18485 : Chain :=
  ⟨⟨174448209682, 185752092672⟩, 20,
    [⟨⟨122520553300, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨145209544651, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r18485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174448209682 185752092672 :=
  path (face J) hinv route14r18485 (by decide +kernel)

/-- Row (2,14), `t = 18576 + 19683z`: buyer `175306993426 + 185752092672z`. -/
def route14r18576 : Chain :=
  ⟨⟨175306993426, 185752092672⟩, 20,
    [⟨⟨92342778427, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨145924390603, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r18576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175306993426 185752092672 :=
  path (face J) hinv route14r18576 (by decide +kernel)

/-- Row (2,14), `t = 18606 + 19683z`: buyer `175590108946 + 185752092672z`. -/
def route14r18606 : Chain :=
  ⟨⟨175590108946, 185752092672⟩, 20,
    [⟨⟨146160054100, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨50807323, 53747712⟩, false, 13, 13⟩,
     ⟨⟨46245954619, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r18606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175590108946 185752092672 :=
  path (face J) hinv route14r18606 (by decide +kernel)

/-- Row (2,14), `t = 18747 + 19683z`: buyer `176920751890 + 185752092672z`. -/
def route14r18747 : Chain :=
  ⟨⟨176920751890, 185752092672⟩, 20,
    [⟨⟨11649103003, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨31064274676, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨36816918139, 38654705664⟩, false, 32, 32⟩], 20⟩

theorem row14r18747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176920751890 185752092672 :=
  path (face J) hinv route14r18747 (by decide +kernel)

/-- Row (2,14), `t = 18921 + 19683z`: buyer `178562821906 + 185752092672z`. -/
def route14r18921 : Chain :=
  ⟨⟨178562821906, 185752092672⟩, 20,
    [⟨⟨148634520859, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r18921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178562821906 185752092672 :=
  path (face J) hinv route14r18921 (by decide +kernel)

/-- Row (2,14), `t = 18980 + 19683z`: buyer `179119615762 + 185752092672z`. -/
def route14r18980 : Chain :=
  ⟨⟨179119615762, 185752092672⟩, 20,
    [⟨⟨167735241460, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨18637249051, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r18980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179119615762 185752092672 :=
  path (face J) hinv route14r18980 (by decide +kernel)

/-- Row (2,14), `t = 19071 + 19683z`: buyer `179978399506 + 185752092672z`. -/
def route14r19071 : Chain :=
  ⟨⟨179978399506, 185752092672⟩, 20,
    [⟨⟨151856774578, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨168539443147, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨37453209652, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18726604795, 19327352832⟩, false, 31, 31⟩], 20⟩

theorem row14r19071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179978399506 185752092672 :=
  path (face J) hinv route14r19071 (by decide +kernel)

/-- Row (2,14), `t = 19092 + 19683z`: buyer `180176580370 + 185752092672z`. -/
def route14r19092 : Chain :=
  ⟨⟨180176580370, 185752092672⟩, 20,
    [⟨⟨14252249035, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨149977802836, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨52134427, 53747712⟩, false, 13, 13⟩,
     ⟨⟨47453914171, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r19092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180176580370 185752092672 :=
  path (face J) hinv route14r19092 (by decide +kernel)

/-- Row (2,14), `t = 19146 + 19683z`: buyer `180686188306 + 185752092672z`. -/
def route14r19146 : Chain :=
  ⟨⟨180686188306, 185752092672⟩, 20,
    [⟨⟨35691098923, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨75200998555, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r19146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180686188306 185752092672 :=
  path (face J) hinv route14r19146 (by decide +kernel)

/-- Row (2,14), `t = 19237 + 19683z`: buyer `181544972050 + 185752092672z`. -/
def route14r19237 : Chain :=
  ⟨⟨181544972050, 185752092672⟩, 20,
    [⟨⟨161373308491, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨75558421531, 77309411328⟩, true, 33, 33⟩], 20⟩

theorem row14r19237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181544972050 185752092672 :=
  path (face J) hinv route14r19237 (by decide +kernel)

/-- Row (2,14), `t = 19334 + 19683z`: buyer `182460378898 + 185752092672z`. -/
def route14r19334 : Chain :=
  ⟨⟨182460378898, 185752092672⟩, 20,
    [⟨⟨153950944690, 156728328192⟩, false, 15, 15⟩,
     ⟨⟨151878821707, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨75939410836, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨72083112724, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨151878821716, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r19334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182460378898 185752092672 :=
  path (face J) hinv route14r19334 (by decide +kernel)

/-- Row (2,14), `t = 19335 + 19683z`: buyer `182469816082 + 185752092672z`. -/
def route14r19335 : Chain :=
  ⟨⟨182469816082, 185752092672⟩, 20,
    [⟨⟨75943338580, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37971669259, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨48057893947, 48922361856⟩, false, 26, 26⟩], 20⟩

theorem row14r19335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182469816082 185752092672 :=
  path (face J) hinv route14r19335 (by decide +kernel)

/-- Row (2,14), `t = 19592 + 19683z`: buyer `184895172370 + 185752092672z`. -/
def route14r19592 : Chain :=
  ⟨⟨184895172370, 185752092672⟩, 20,
    [⟨⟨14625497035, 14693280768⟩, true, 10, 10⟩,
     ⟨⟨32464447282, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5410741195, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨601193467, 603979776⟩, true, 26, 26⟩,
     ⟨⟨153905527819, 154618822656⟩, false, 34, 34⟩], 20⟩

theorem row14r19592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184895172370 185752092672 :=
  path (face J) hinv route14r19592 (by decide +kernel)

/-- Row (2,14), `t = 19664 + 19683z`: buyer `185574649618 + 185752092672z`. -/
def route14r19664 : Chain :=
  ⟨⟨185574649618, 185752092672⟩, 20,
    [⟨⟨154471120219, 154618822656⟩, true, 34, 34⟩], 20⟩

theorem row14r19664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185574649618 185752092672 :=
  path (face J) hinv route14r19664 (by decide +kernel)

end CollatzConjecture.UnifiedTernary19683Row14
