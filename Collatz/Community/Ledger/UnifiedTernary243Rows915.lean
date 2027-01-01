import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-243 lines on rows (2,9)-(2,15)

Formalizes the 31 exact face-price Bottom-helper paths of n-1c4052e950:
rows (2,9)-(2,15) at the listed `t (mod 243)` classes, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
31 whole ternary progressions only (each 1/243 of its row parameter,
not lifts of previously known ternary classes): no whole row is
closed, neither callback is discharged, and Collatz itself remains
open. Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. -/

namespace CollatzConjecture.UnifiedTernary243Rows915
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9), `t = 204 + 243z`: buyer `60403474 + 71663616z`. -/
def route9r204 : Chain :=
  ⟨⟨60403474, 71663616⟩, 15,
    [⟨⟨31817467, 37748736⟩, false, 22, 22⟩], 15⟩

theorem row9r204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60403474 71663616 :=
  path (face J) hinv route9r204 (by decide +kernel)

/-- Row (2,10), `t = 41 + 243z`: buyer `24571666 + 143327232z`. -/
def route10r41 : Chain :=
  ⟨⟨24571666, 143327232⟩, 16,
    [⟨⟨12943099, 75497472⟩, false, 23, 23⟩], 16⟩

theorem row10r41_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24571666 143327232 :=
  path (face J) hinv route10r41 (by decide +kernel)

/-- Row (2,10), `t = 218 + 243z`: buyer `128970514 + 143327232z`. -/
def route10r218 : Chain :=
  ⟨⟨128970514, 143327232⟩, 16,
    [⟨⟨108818866, 120932352⟩, false, 11, 11⟩,
     ⟨⟨33967540, 37748736⟩, true, 22, 22⟩,
     ⟨⟨3582514, 3981312⟩, false, 14, 14⟩,
     ⟨⟨50951314, 56623104⟩, true, 21, 21⟩,
     ⟨⟨28660114, 31850496⟩, false, 17, 17⟩], 16⟩

theorem row10r218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128970514 143327232 :=
  path (face J) hinv route10r218 (by decide +kernel)

/-- Row (2,11), `t = 12 + 243z`: buyer `14249746 + 286654464z`. -/
def route11r12 : Chain :=
  ⟨⟨14249746, 286654464⟩, 17,
    [⟨⟨3753010, 75497472⟩, true, 23, 23⟩,
     ⟨⟨1127188, 22674816⟩, false, 7, 7⟩,
     ⟨⟨9499915, 191102976⟩, false, 18, 18⟩,
     ⟨⟨175924, 3538944⟩, true, 17, 17⟩,
     ⟨⟨4123, 82944⟩, false, 10, 10⟩,
     ⟨⟨3753019, 75497472⟩, false, 23, 23⟩], 17⟩

theorem row11r12_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14249746 286654464 :=
  path (face J) hinv route11r12 (by decide +kernel)

/-- Row (2,11), `t = 107 + 243z`: buyer `126316306 + 286654464z`. -/
def route11r107 : Chain :=
  ⟨⟨126316306, 286654464⟩, 17,
    [⟨⟨10526356, 23887872⟩, true, 15, 15⟩,
     ⟨⟨99805618, 226492416⟩, true, 23, 23⟩,
     ⟨⟨112281364, 254803968⟩, true, 20, 20⟩,
     ⟨⟨8317108, 18874368⟩, false, 21, 21⟩,
     ⟨⟨37426987, 84934656⟩, true, 20, 20⟩,
     ⟨⟨28070290, 63700992⟩, false, 18, 18⟩], 17⟩

theorem row11r107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126316306 286654464 :=
  path (face J) hinv route11r107 (by decide +kernel)

/-- Row (2,11), `t = 125 + 243z`: buyer `147549970 + 286654464z`. -/
def route11r125 : Chain :=
  ⟨⟨147549970, 286654464⟩, 17,
    [⟨⟨12295828, 23887872⟩, true, 15, 15⟩,
     ⟨⟨24591691, 47775744⟩, false, 16, 16⟩,
     ⟨⟨38860939, 75497472⟩, false, 23, 23⟩,
     ⟨⟨131155732, 254803968⟩, true, 20, 20⟩,
     ⟨⟨19430290, 37748736⟩, false, 22, 22⟩,
     ⟨⟨2428786, 4718592⟩, true, 19, 19⟩,
     ⟨⟨32788882, 63700992⟩, false, 18, 18⟩], 17⟩

theorem row11r125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147549970 286654464 :=
  path (face J) hinv route11r125 (by decide +kernel)

/-- Row (2,11), `t = 203 + 243z`: buyer `239562514 + 286654464z`. -/
def route11r203 : Chain :=
  ⟨⟨239562514, 286654464⟩, 17,
    [⟨⟨126189307, 150994944⟩, false, 24, 24⟩], 17⟩

theorem row11r203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239562514 286654464 :=
  path (face J) hinv route11r203 (by decide +kernel)

/-- Row (2,11), `t = 227 + 243z`: buyer `267874066 + 286654464z`. -/
def route11r227 : Chain :=
  ⟨⟨267874066, 286654464⟩, 17,
    [⟨⟨22322836, 23887872⟩, true, 15, 15⟩,
     ⟨⟨141102388, 150994944⟩, false, 24, 24⟩], 17⟩

theorem row11r227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 267874066 286654464 :=
  path (face J) hinv route11r227 (by decide +kernel)

/-- Row (2,11), `t = 242 + 243z`: buyer `285568786 + 286654464z`. -/
def route11r242 : Chain :=
  ⟨⟨285568786, 286654464⟩, 17,
    [⟨⟨23797396, 23887872⟩, true, 15, 15⟩,
     ⟨⟨18802891, 18874368⟩, true, 21, 21⟩,
     ⟨⟨253839124, 254803968⟩, true, 20, 20⟩,
     ⟨⟨9401419, 9437184⟩, false, 20, 20⟩,
     ⟨⟨278875, 279936⟩, true, 7, 7⟩,
     ⟨⟨63459730, 63700992⟩, false, 18, 18⟩], 17⟩

theorem row11r242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 285568786 286654464 :=
  path (face J) hinv route11r242 (by decide +kernel)

/-- Row (2,12), `t = 114 + 243z`: buyer `269643538 + 573308928z`. -/
def route12r114 : Chain :=
  ⟨⟨269643538, 573308928⟩, 18,
    [⟨⟨7490098, 15925248⟩, true, 16, 16⟩,
     ⟨⟨213051826, 452984832⟩, true, 24, 24⟩,
     ⟨⟨239683348, 509607936⟩, true, 21, 21⟩,
     ⟨⟨17754292, 37748736⟩, false, 22, 22⟩,
     ⟨⟨79894315, 169869312⟩, true, 21, 21⟩,
     ⟨⟨59920786, 127401984⟩, false, 19, 19⟩], 18⟩

theorem row12r114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 269643538 573308928 :=
  path (face J) hinv route12r114 (by decide +kernel)

/-- Row (2,12), `t = 115 + 243z`: buyer `272002834 + 573308928z`. -/
def route12r115 : Chain :=
  ⟨⟨272002834, 573308928⟩, 18,
    [⟨⟨143277211, 301989888⟩, true, 25, 25⟩], 18⟩

theorem row12r115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 272002834 573308928 :=
  path (face J) hinv route12r115 (by decide +kernel)

/-- Row (2,12), `t = 123 + 243z`: buyer `290877202 + 573308928z`. -/
def route12r123 : Chain :=
  ⟨⟨290877202, 573308928⟩, 18,
    [⟨⟨8079922, 15925248⟩, true, 16, 16⟩,
     ⟨⟨48479563, 95551488⟩, false, 17, 17⟩,
     ⟨⟨76609675, 150994944⟩, false, 24, 24⟩,
     ⟨⟨258557716, 509607936⟩, true, 21, 21⟩,
     ⟨⟨28728532, 56623104⟩, false, 21, 21⟩,
     ⟨⟨12119851, 23887872⟩, true, 15, 15⟩,
     ⟨⟨284059, 559872⟩, true, 8, 8⟩,
     ⟨⟨64639378, 127401984⟩, false, 19, 19⟩], 18⟩

theorem row12r123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 290877202 573308928 :=
  path (face J) hinv route12r123 (by decide +kernel)

/-- Row (2,12), `t = 150 + 243z`: buyer `354578194 + 573308928z`. -/
def route12r150 : Chain :=
  ⟨⟨354578194, 573308928⟩, 18,
    [⟨⟨140080267, 226492416⟩, false, 23, 23⟩,
     ⟨⟨29548180, 47775744⟩, false, 16, 16⟩,
     ⟨⟨21035764, 34012224⟩, false, 6, 6⟩,
     ⟨⟨105060187, 169869312⟩, false, 21, 21⟩,
     ⟨⟨93386827, 150994944⟩, true, 24, 24⟩,
     ⟨⟨93386674, 150994944⟩, false, 24, 24⟩,
     ⟨⟨346267, 559872⟩, true, 8, 8⟩,
     ⟨⟨78795154, 127401984⟩, false, 19, 19⟩], 18⟩

theorem row12r150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 354578194 573308928 :=
  path (face J) hinv route12r150 (by decide +kernel)

/-- Row (2,12), `t = 162 + 243z`: buyer `382889746 + 573308928z`. -/
def route12r162 : Chain :=
  ⟨⟨382889746, 573308928⟩, 18,
    [⟨⟨201686779, 301989888⟩, false, 25, 25⟩], 18⟩

theorem row12r162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 382889746 573308928 :=
  path (face J) hinv route12r162 (by decide +kernel)

/-- Row (2,12), `t = 212 + 243z`: buyer `500854546 + 573308928z`. -/
def route12r212 : Chain :=
  ⟨⟨500854546, 573308928⟩, 18,
    [⟨⟨49467115, 56623104⟩, true, 21, 21⟩,
     ⟨⟨197868466, 226492416⟩, true, 23, 23⟩,
     ⟨⟨131912308, 150994944⟩, false, 24, 24⟩], 18⟩

theorem row12r212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 500854546 573308928 :=
  path (face J) hinv route12r212 (by decide +kernel)

/-- Row (2,13), `t = 0 + 243z`: buyer `4222738 + 1146617856z`. -/
def route13r0 : Chain :=
  ⟨⟨4222738, 1146617856⟩, 19,
    [⟨⟨117298, 31850496⟩, true, 17, 17⟩,
     ⟨⟨703819, 191102976⟩, false, 18, 18⟩,
     ⟨⟨1112203, 301989888⟩, false, 25, 25⟩,
     ⟨⟨3753748, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨416980, 113246208⟩, false, 22, 22⟩,
     ⟨⟨175915, 47775744⟩, true, 16, 16⟩,
     ⟨⟨4123, 1119744⟩, true, 9, 9⟩,
     ⟨⟨938386, 254803968⟩, false, 20, 20⟩], 19⟩

theorem row13r0_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4222738 1146617856 :=
  path (face J) hinv route13r0 (by decide +kernel)

/-- Row (2,13), `t = 54 + 243z`: buyer `259026706 + 1146617856z`. -/
def route13r54 : Chain :=
  ⟨⟨259026706, 1146617856⟩, 19,
    [⟨⟨102331531, 452984832⟩, false, 24, 24⟩,
     ⟨⟨21585556, 95551488⟩, false, 17, 17⟩,
     ⟨⟨136442098, 603979776⟩, true, 26, 26⟩,
     ⟨⟨34110523, 150994944⟩, false, 24, 24⟩,
     ⟨⟨72851284, 322486272⟩, true, 14, 14⟩,
     ⟨⟨57561490, 254803968⟩, false, 20, 20⟩], 19⟩

theorem row13r54_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 259026706 1146617856 :=
  path (face J) hinv route13r54 (by decide +kernel)

/-- Row (2,13), `t = 117 + 243z`: buyer `556298002 + 1146617856z`. -/
def route13r117 : Chain :=
  ⟨⟨556298002, 1146617856⟩, 19,
    [⟨⟨15452722, 31850496⟩, true, 17, 17⟩,
     ⟨⟨439544242, 905969664⟩, true, 25, 25⟩,
     ⟨⟨494487316, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨36628660, 75497472⟩, false, 23, 23⟩,
     ⟨⟨164828971, 339738624⟩, true, 22, 22⟩,
     ⟨⟨123621778, 254803968⟩, false, 20, 20⟩], 19⟩

theorem row13r117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 556298002 1146617856 :=
  path (face J) hinv route13r117 (by decide +kernel)

/-- Row (2,13), `t = 135 + 243z`: buyer `641232658 + 1146617856z`. -/
def route13r135 : Chain :=
  ⟨⟨641232658, 1146617856⟩, 19,
    [⟨⟨253326475, 452984832⟩, false, 24, 24⟩,
     ⟨⟨53436052, 95551488⟩, false, 17, 17⟩,
     ⟨⟨30057778, 53747712⟩, false, 13, 13⟩,
     ⟨⟨168884299, 301989888⟩, true, 25, 25⟩,
     ⟨⟨168884146, 301989888⟩, false, 25, 25⟩,
     ⟨⟨626203, 1119744⟩, true, 9, 9⟩,
     ⟨⟨142496146, 254803968⟩, false, 20, 20⟩], 19⟩

theorem row13r135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 641232658 1146617856 :=
  path (face J) hinv route13r135 (by decide +kernel)

/-- Row (2,13), `t = 141 + 243z`: buyer `669544210 + 1146617856z`. -/
def route13r141 : Chain :=
  ⟨⟨669544210, 1146617856⟩, 19,
    [⟨⟨352681723, 603979776⟩, false, 26, 26⟩], 19⟩

theorem row13r141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 669544210 1146617856 :=
  path (face J) hinv route13r141 (by decide +kernel)

/-- Row (2,13), `t = 166 + 243z`: buyer `787509010 + 1146617856z`. -/
def route13r166 : Chain :=
  ⟨⟨787509010, 1146617856⟩, 19,
    [⟨⟨77778667, 113246208⟩, true, 22, 22⟩,
     ⟨⟨311114674, 452984832⟩, true, 24, 24⟩,
     ⟨⟨207409780, 301989888⟩, false, 25, 25⟩], 19⟩

theorem row13r166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 787509010 1146617856 :=
  path (face J) hinv route13r166 (by decide +kernel)

/-- Row (2,13), `t = 216 + 243z`: buyer `1023438610 + 1146617856z`. -/
def route13r216 : Chain :=
  ⟨⟨1023438610, 1146617856⟩, 19,
    [⟨⟨404321419, 452984832⟩, false, 24, 24⟩,
     ⟨⟨85286548, 95551488⟩, false, 17, 17⟩,
     ⟨⟨808642891, 905969664⟩, true, 25, 25⟩,
     ⟨⟨269547634, 301989888⟩, true, 25, 25⟩,
     ⟨⟨431763220, 483729408⟩, true, 13, 13⟩,
     ⟨⟨151620427, 169869312⟩, false, 21, 21⟩,
     ⟨⟨999451, 1119744⟩, true, 9, 9⟩,
     ⟨⟨227430802, 254803968⟩, false, 20, 20⟩], 19⟩

theorem row13r216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1023438610 1146617856 :=
  path (face J) hinv route13r216 (by decide +kernel)

/-- Row (2,13), `t = 239 + 243z`: buyer `1131966226 + 1146617856z`. -/
def route13r239 : Chain :=
  ⟨⟨1131966226, 1146617856⟩, 19,
    [⟨⟨596262043, 603979776⟩, true, 26, 26⟩], 19⟩

theorem row13r239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1131966226 1146617856 :=
  path (face J) hinv route13r239 (by decide +kernel)

/-- Row (2,14), `t = 10 + 243z`: buyer `96235282 + 2293235712z`. -/
def route14r10 : Chain :=
  ⟨⟨96235282, 2293235712⟩, 20,
    [⟨⟨50691835, 1207959552⟩, false, 27, 27⟩], 20⟩

theorem row14r10_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96235282 2293235712 :=
  path (face J) hinv route14r10 (by decide +kernel)

/-- Row (2,14), `t = 13 + 243z`: buyer `124546834 + 2293235712z`. -/
def route14r13 : Chain :=
  ⟨⟨124546834, 2293235712⟩, 20,
    [⟨⟨110708299, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨256267, 4718592⟩, true, 19, 19⟩,
     ⟨⟨3075220, 56623104⟩, false, 21, 21⟩,
     ⟨⟨10378900, 191102976⟩, true, 18, 18⟩,
     ⟨⟨65604916, 1207959552⟩, false, 27, 27⟩], 20⟩

theorem row14r13_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124546834 2293235712 :=
  path (face J) hinv route14r13 (by decide +kernel)

/-- Row (2,14), `t = 59 + 243z`: buyer `558657298 + 2293235712z`. -/
def route14r59 : Chain :=
  ⟨⟨558657298, 2293235712⟩, 20,
    [⟨⟨294272155, 1207959552⟩, true, 27, 27⟩], 20⟩

theorem row14r59_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 558657298 2293235712 :=
  path (face J) hinv route14r59 (by decide +kernel)

/-- Row (2,14), `t = 144 + 243z`: buyer `1360817938 + 2293235712z`. -/
def route14r144 : Chain :=
  ⟨⟨1360817938, 2293235712⟩, 20,
    [⟨⟨134401771, 226492416⟩, true, 23, 23⟩,
     ⟨⟨537607090, 905969664⟩, true, 25, 25⟩,
     ⟨⟨358404724, 603979776⟩, false, 26, 26⟩], 20⟩

theorem row14r144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1360817938 2293235712 :=
  path (face J) hinv route14r144 (by decide +kernel)

/-- Row (2,15), `t = 8 + 243z`: buyer `157576978 + 4586471424z`. -/
def route15r8 : Chain :=
  ⟨⟨157576978, 4586471424⟩, 21,
    [⟨⟨12464587, 362797056⟩, true, 11, 11⟩,
     ⟨⟨19697131, 573308928⟩, true, 18, 18⟩,
     ⟨⟨78788530, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨41501755, 1207959552⟩, false, 27, 27⟩], 21⟩

theorem row15r8_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157576978 4586471424 :=
  path (face J) hinv route15r8 (by decide +kernel)

/-- Row (2,15), `t = 67 + 243z`: buyer `1271164690 + 4586471424z`. -/
def route15r67 : Chain :=
  ⟨⟨1271164690, 4586471424⟩, 21,
    [⟨⟨1129924171, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨536272660, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨188320690, 679477248⟩, true, 23, 23⟩,
     ⟨⟨669584692, 2415919104⟩, false, 28, 28⟩], 21⟩

theorem row15r67_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1271164690 4586471424 :=
  path (face J) hinv route15r67 (by decide +kernel)

/-- Row (2,15), `t = 90 + 243z`: buyer `1705275154 + 4586471424z`. -/
def route15r90 : Chain :=
  ⟨⟨1705275154, 4586471424⟩, 21,
    [⟨⟨898251931, 2415919104⟩, true, 28, 28⟩], 21⟩

theorem row15r90_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1705275154 4586471424 :=
  path (face J) hinv route15r90 (by decide +kernel)

/-- Row (2,15), `t = 187 + 243z`: buyer `3536088850 + 4586471424z`. -/
def route15r187 : Chain :=
  ⟨⟨3536088850, 4586471424⟩, 21,
    [⟨⟨1862631163, 2415919104⟩, false, 28, 28⟩], 21⟩

theorem row15r187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3536088850 4586471424 :=
  path (face J) hinv route15r187 (by decide +kernel)

end CollatzConjecture.UnifiedTernary243Rows915
