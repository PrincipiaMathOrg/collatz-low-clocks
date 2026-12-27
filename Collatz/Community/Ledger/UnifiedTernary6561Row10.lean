import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,10): 115 new classes

Formalizes the 115 new exact face-price Bottom-helper paths of
n-9cea11624a on row (2,10) (t list in note.md, mod 6561), each
at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 115 whole ternary progressions only (each 1/6561
of the row parameter, not lifts of the 113 mod-2187 classes,
whose 339 lifts are excluded; parents t=857, 874, 1172, 1304,
1343, 1532, 2033 mod 2187 have all three lifts paid by separate
certificates, no mod-2187 certificate): no whole row is closed,
neither callback is discharged, and Collatz itself remains open.
Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Binary overlap not computed, no net coverage
claimed. -/

namespace CollatzConjecture.UnifiedTernary6561Row10
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,10), `t = 101 + 6561z`: buyer `59961106 + 3869835264z`. -/
def route10r101 : Chain :=
  ⟨⟨59961106, 3869835264⟩, 16,
    [⟨⟨50592178, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨9358354, 603979776⟩, true, 26, 26⟩,
     ⟨⟨5922091, 382205952⟩, true, 19, 19⟩,
     ⟨⟨23688370, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨13324690, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59961106 3869835264 :=
  path (face J) hinv route10r101 (by decide +kernel)

/-- Row (2,10), `t = 281 + 6561z`: buyer `166129426 + 3869835264z`. -/
def route10r281 : Chain :=
  ⟨⟨166129426, 3869835264⟩, 16,
    [⟨⟨103713778, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨36917650, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166129426 3869835264 :=
  path (face J) hinv route10r281 (by decide +kernel)

/-- Row (2,10), `t = 299 + 6561z`: buyer `176746258 + 3869835264z`. -/
def route10r299 : Chain :=
  ⟨⟨176746258, 3869835264⟩, 16,
    [⟨⟨110341819, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨39276946, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176746258 3869835264 :=
  path (face J) hinv route10r299 (by decide +kernel)

/-- Row (2,10), `t = 344 + 6561z`: buyer `203288338 + 3869835264z`. -/
def route10r344 : Chain :=
  ⟨⟨203288338, 3869835264⟩, 16,
    [⟨⟨171524530, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨126911899, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5646898, 107495424⟩, true, 14, 14⟩,
     ⟨⟨20077867, 382205952⟩, true, 19, 19⟩,
     ⟨⟨80311474, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨45175186, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203288338 3869835264 :=
  path (face J) hinv route10r344 (by decide +kernel)

/-- Row (2,10), `t = 348 + 6561z`: buyer `205647634 + 3869835264z`. -/
def route10r348 : Chain :=
  ⟨⟨205647634, 3869835264⟩, 16,
    [⟨⟨121865266, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨12036043, 226492416⟩, true, 23, 23⟩,
     ⟨⟨30466324, 573308928⟩, false, 18, 18⟩,
     ⟨⟨64192402, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205647634 3869835264 :=
  path (face J) hinv route10r348 (by decide +kernel)

/-- Row (2,10), `t = 405 + 6561z`: buyer `239267602 + 3869835264z`. -/
def route10r405 : Chain :=
  ⟨⟨239267602, 3869835264⟩, 16,
    [⟨⟨84022642, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨18671698, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 239267602 3869835264 :=
  path (face J) hinv route10r405 (by decide +kernel)

/-- Row (2,10), `t = 632 + 6561z`: buyer `373157650 + 3869835264z`. -/
def route10r632 : Chain :=
  ⟨⟨373157650, 3869835264⟩, 16,
    [⟨⟨116480242, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨262080532, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨29120050, 301989888⟩, false, 25, 25⟩,
     ⟨⟨82923922, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 373157650 3869835264 :=
  path (face J) hinv route10r632 (by decide +kernel)

/-- Row (2,10), `t = 672 + 6561z`: buyer `396750610 + 3869835264z`. -/
def route10r672 : Chain :=
  ⟨⟨396750610, 3869835264⟩, 16,
    [⟨⟨247689451, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 396750610 3869835264 :=
  path (face J) hinv route10r672 (by decide +kernel)

/-- Row (2,10), `t = 695 + 6561z`: buyer `410316562 + 3869835264z`. -/
def route10r695 : Chain :=
  ⟨⟨410316562, 3869835264⟩, 16,
    [⟨⟨346204594, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨96059476, 905969664⟩, true, 25, 25⟩,
     ⟨⟨64039636, 603979776⟩, false, 26, 26⟩,
     ⟨⟨288178363, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨91181458, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 410316562 3869835264 :=
  path (face J) hinv route10r695 (by decide +kernel)

/-- Row (2,10), `t = 743 + 6561z`: buyer `438628114 + 3869835264z`. -/
def route10r743 : Chain :=
  ⟨⟨438628114, 3869835264⟩, 16,
    [⟨⟨273833371, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 438628114 3869835264 :=
  path (face J) hinv route10r743 (by decide +kernel)

/-- Row (2,10), `t = 758 + 6561z`: buyer `447475474 + 3869835264z`. -/
def route10r758 : Chain :=
  ⟨⟨447475474, 3869835264⟩, 16,
    [⟨⟨377557426, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨139678363, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨12429874, 107495424⟩, true, 14, 14⟩,
     ⟨⟨52379380, 452984832⟩, false, 24, 24⟩,
     ⟨⟨52379371, 452984832⟩, true, 24, 24⟩,
     ⟨⟨99438994, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 447475474 3869835264 :=
  path (face J) hinv route10r758 (by decide +kernel)

/-- Row (2,10), `t = 849 + 6561z`: buyer `501149458 + 3869835264z`. -/
def route10r849 : Chain :=
  ⟨⟨501149458, 3869835264⟩, 16,
    [⟨⟨422844850, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨148488724, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨312865138, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 501149458 3869835264 :=
  path (face J) hinv route10r849 (by decide +kernel)

/-- Row (2,10), `t = 857 + 6561z`: buyer `505868050 + 3869835264z`. -/
def route10r857 : Chain :=
  ⟨⟨505868050, 3869835264⟩, 16,
    [⟨⟨426826162, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨266465467, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨14051890, 107495424⟩, true, 14, 14⟩,
     ⟨⟨66616363, 509607936⟩, false, 21, 21⟩,
     ⟨⟨157905451, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨88821874, 679477248⟩, false, 23, 23⟩,
     ⟨⟨266465611, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨112415122, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 505868050 3869835264 :=
  path (face J) hinv route10r857 (by decide +kernel)

/-- Row (2,10), `t = 874 + 6561z`: buyer `515895058 + 3869835264z`. -/
def route10r874 : Chain :=
  ⟨⟨515895058, 3869835264⟩, 16,
    [⟨⟨362329588, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨33968395, 254803968⟩, false, 20, 20⟩,
     ⟨⟨322070644, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2830699, 21233664⟩, false, 18, 18⟩,
     ⟨⟨135873595, 1019215872⟩, false, 22, 22⟩], 16⟩

theorem row10r874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 515895058 3869835264 :=
  path (face J) hinv route10r874 (by decide +kernel)

/-- Row (2,10), `t = 882 + 6561z`: buyer `520613650 + 3869835264z`. -/
def route10r882 : Chain :=
  ⟨⟨520613650, 3869835264⟩, 16,
    [⟨⟨411349051, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨162508267, 1207959552⟩, true, 27, 27⟩], 16⟩

theorem row10r882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 520613650 3869835264 :=
  path (face J) hinv route10r882 (by decide +kernel)

/-- Row (2,10), `t = 956 + 6561z`: buyer `564260626 + 3869835264z`. -/
def route10r956 : Chain :=
  ⟨⟨564260626, 3869835264⟩, 16,
    [⟨⟨352265131, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨125391250, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 564260626 3869835264 :=
  path (face J) hinv route10r956 (by decide +kernel)

/-- Row (2,10), `t = 970 + 6561z`: buyer `572518162 + 3869835264z`. -/
def route10r970 : Chain :=
  ⟨⟨572518162, 3869835264⟩, 16,
    [⟨⟨483062194, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨178710130, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨226180018, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨150786676, 1019215872⟩, false, 22, 22⟩], 16⟩

theorem row10r970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 572518162 3869835264 :=
  path (face J) hinv route10r970 (by decide +kernel)

/-- Row (2,10), `t = 1028 + 6561z`: buyer `606727954 + 3869835264z`. -/
def route10r1028 : Chain :=
  ⟨⟨606727954, 3869835264⟩, 16,
    [⟨⟨511926706, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨107984539, 688747536⟩, false, 4, 4⟩,
     ⟨⟨378777268, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨16853554, 107495424⟩, false, 14, 14⟩,
     ⟨⟨239694994, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨134828434, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 606727954 3869835264 :=
  path (face J) hinv route10r1028 (by decide +kernel)

/-- Row (2,10), `t = 1172 + 6561z`: buyer `691662610 + 3869835264z`. -/
def route10r1172 : Chain :=
  ⟨⟨691662610, 3869835264⟩, 16,
    [⟨⟨583590322, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨485776747, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨19212850, 107495424⟩, true, 14, 14⟩,
     ⟨⟨121444210, 679477248⟩, true, 23, 23⟩,
     ⟨⟨614811412, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨26987563, 150994944⟩, false, 24, 24⟩,
     ⟨⟨153702802, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 691662610 3869835264 :=
  path (face J) hinv route10r1172 (by decide +kernel)

/-- Row (2,10), `t = 1304 + 6561z`: buyer `769519378 + 3869835264z`. -/
def route10r1304 : Chain :=
  ⟨⟨769519378, 3869835264⟩, 16,
    [⟨⟨684017227, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨240203314, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4222324, 21233664⟩, true, 18, 18⟩,
     ⟨⟨5629771, 28311552⟩, false, 20, 20⟩,
     ⟨⟨405343540, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r1304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 769519378 3869835264 :=
  path (face J) hinv route10r1304 (by decide +kernel)

/-- Row (2,10), `t = 1343 + 6561z`: buyer `792522514 + 3869835264z`. -/
def route10r1343 : Chain :=
  ⟨⟨792522514, 3869835264⟩, 16,
    [⟨⟨668690866, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨417460411, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨22014514, 107495424⟩, true, 14, 14⟩,
     ⟨⟨11596123, 56623104⟩, true, 21, 21⟩,
     ⟨⟨123691924, 603979776⟩, false, 26, 26⟩,
     ⟨⟨61845940, 301989888⟩, false, 25, 25⟩,
     ⟨⟨773947, 3779136⟩, true, 6, 6⟩,
     ⟨⟨176116114, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 792522514 3869835264 :=
  path (face J) hinv route10r1343 (by decide +kernel)

/-- Row (2,10), `t = 1532 + 6561z`: buyer `903999250 + 3869835264z`. -/
def route10r1532 : Chain :=
  ⟨⟨903999250, 3869835264⟩, 16,
    [⟨⟨762749362, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨160892443, 688747536⟩, false, 4, 4⟩,
     ⟨⟨846543412, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨141090580, 603979776⟩, true, 26, 26⟩,
     ⟨⟨39681748, 169869312⟩, false, 21, 21⟩,
     ⟨⟨5580235, 23887872⟩, true, 15, 15⟩,
     ⟨⟨200888722, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 903999250 3869835264 :=
  path (face J) hinv route10r1532 (by decide +kernel)

/-- Row (2,10), `t = 1604 + 6561z`: buyer `946466578 + 3869835264z`. -/
def route10r1604 : Chain :=
  ⟨⟨946466578, 3869835264⟩, 16,
    [⟨⟨798581170, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨590874418, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨147718612, 603979776⟩, true, 26, 26⟩,
     ⟨⟨36929611, 150994944⟩, false, 24, 24⟩,
     ⟨⟨249274900, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨210325906, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 946466578 3869835264 :=
  path (face J) hinv route10r1604 (by decide +kernel)

/-- Row (2,10), `t = 1613 + 6561z`: buyer `951774994 + 3869835264z`. -/
def route10r1613 : Chain :=
  ⟨⟨951774994, 3869835264⟩, 16,
    [⟨⟨594188443, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨211505554, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 951774994 3869835264 :=
  path (face J) hinv route10r1613 (by decide +kernel)

/-- Row (2,10), `t = 1631 + 6561z`: buyer `962391826 + 3869835264z`. -/
def route10r1631 : Chain :=
  ⟨⟨962391826, 3869835264⟩, 16,
    [⟨⟨600816475, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨213864850, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 962391826 3869835264 :=
  path (face J) hinv route10r1631 (by decide +kernel)

/-- Row (2,10), `t = 1640 + 6561z`: buyer `967700242 + 3869835264z`. -/
def route10r1640 : Chain :=
  ⟨⟨967700242, 3869835264⟩, 16,
    [⟨⟨459279604, 1836660096⟩, false, 7, 7⟩,
     ⟨⟨604130491, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨26880562, 107495424⟩, true, 14, 14⟩,
     ⟨⟨95575339, 382205952⟩, true, 19, 19⟩,
     ⟨⟨382301362, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨215044498, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 967700242 3869835264 :=
  path (face J) hinv route10r1640 (by decide +kernel)

/-- Row (2,10), `t = 1764 + 6561z`: buyer `1040838418 + 3869835264z`. -/
def route10r1764 : Chain :=
  ⟨⟨1040838418, 3869835264⟩, 16,
    [⟨⟨649790299, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r1764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1040838418 3869835264 :=
  path (face J) hinv route10r1764 (by decide +kernel)

/-- Row (2,10), `t = 1790 + 6561z`: buyer `1056173842 + 3869835264z`. -/
def route10r1790 : Chain :=
  ⟨⟨1056173842, 3869835264⟩, 16,
    [⟨⟨938821195, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨417253780, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨659363995, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨156470194, 573308928⟩, true, 18, 18⟩,
     ⟨⟨556338484, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r1790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1056173842 3869835264 :=
  path (face J) hinv route10r1790 (by decide +kernel)

/-- Row (2,10), `t = 1906 + 6561z`: buyer `1124593426 + 3869835264z`. -/
def route10r1906 : Chain :=
  ⟨⟨1124593426, 3869835264⟩, 16,
    [⟨⟨702078139, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨702078130, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨888567643, 3057647616⟩, true, 22, 22⟩], 16⟩

theorem row10r1906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1124593426 3869835264 :=
  path (face J) hinv route10r1906 (by decide +kernel)

/-- Row (2,10), `t = 1928 + 6561z`: buyer `1137569554 + 3869835264z`. -/
def route10r1928 : Chain :=
  ⟨⟨1137569554, 3869835264⟩, 16,
    [⟨⟨959824306, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1065268594, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨355089556, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1065269044, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨22193074, 75497472⟩, false, 23, 23⟩,
     ⟨⟨252793234, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1137569554 3869835264 :=
  path (face J) hinv route10r1928 (by decide +kernel)

/-- Row (2,10), `t = 1973 + 6561z`: buyer `1164111634 + 3869835264z`. -/
def route10r1973 : Chain :=
  ⟨⟨1164111634, 3869835264⟩, 16,
    [⟨⟨552498292, 1836660096⟩, false, 7, 7⟩,
     ⟨⟨363374578, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨258691474, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r1973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1164111634 3869835264 :=
  path (face J) hinv route10r1973 (by decide +kernel)

/-- Row (2,10), `t = 1986 + 6561z`: buyer `1171779346 + 3869835264z`. -/
def route10r1986 : Chain :=
  ⟨⟨1171779346, 3869835264⟩, 16,
    [⟨⟨988688818, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨548652052, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨462925387, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨411488587, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1808299, 5971968⟩, true, 13, 13⟩,
     ⟨⟨731536075, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r1986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1171779346 3869835264 :=
  path (face J) hinv route10r1986 (by decide +kernel)

/-- Row (2,10), `t = 2012 + 6561z`: buyer `1187114770 + 3869835264z`. -/
def route10r2012 : Chain :=
  ⟨⟨1187114770, 3869835264⟩, 16,
    [⟨⟨1001628082, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨277916212, 905969664⟩, true, 25, 25⟩,
     ⟨⟨741109780, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨87934411, 286654464⟩, false, 17, 17⟩,
     ⟨⟨741109906, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨416874322, 1358954496⟩, false, 24, 24⟩], 16⟩

theorem row10r2012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1187114770 3869835264 :=
  path (face J) hinv route10r2012 (by decide +kernel)

/-- Row (2,10), `t = 2022 + 6561z`: buyer `1193013010 + 3869835264z`. -/
def route10r2022 : Chain :=
  ⟨⟨1193013010, 3869835264⟩, 16,
    [⟨⟨1006604722, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨744792139, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨744792148, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r2022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1193013010 3869835264 :=
  path (face J) hinv route10r2022 (by decide +kernel)

/-- Row (2,10), `t = 2033 + 6561z`: buyer `1199501074 + 3869835264z`. -/
def route10r2033 : Chain :=
  ⟨⟨1199501074, 3869835264⟩, 16,
    [⟨⟨1066223179, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2468107, 7962624⟩, true, 15, 15⟩,
     ⟨⟨374421259, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨748842571, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨631835956, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r2033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1199501074 3869835264 :=
  path (face J) hinv route10r2033 (by decide +kernel)

/-- Row (2,10), `t = 2045 + 6561z`: buyer `1206578962 + 3869835264z`. -/
def route10r2045 : Chain :=
  ⟨⟨1206578962, 3869835264⟩, 16,
    [⟨⟨376630651, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨268128658, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r2045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1206578962 3869835264 :=
  path (face J) hinv route10r2045 (by decide +kernel)

/-- Row (2,10), `t = 2126 + 6561z`: buyer `1254354706 + 3869835264z`. -/
def route10r2126 : Chain :=
  ⟨⟨1254354706, 3869835264⟩, 16,
    [⟨⟨391543732, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨73414450, 226492416⟩, false, 23, 23⟩,
     ⟨⟨278745490, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r2126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1254354706 3869835264 :=
  path (face J) hinv route10r2126 (by decide +kernel)

/-- Row (2,10), `t = 2259 + 6561z`: buyer `1332801298 + 3869835264z`. -/
def route10r2259 : Chain :=
  ⟨⟨1332801298, 3869835264⟩, 16,
    [⟨⟨1053077563, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨234017236, 679477248⟩, true, 23, 23⟩,
     ⟨⟨526538836, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨468034507, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨416030644, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r2259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1332801298 3869835264 :=
  path (face J) hinv route10r2259 (by decide +kernel)

/-- Row (2,10), `t = 2288 + 6561z`: buyer `1349906194 + 3869835264z`. -/
def route10r2288 : Chain :=
  ⟨⟨1349906194, 3869835264⟩, 16,
    [⟨⟨842739787, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨421369876, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨63276850, 181398528⟩, true, 10, 10⟩,
     ⟨⟨210684916, 603979776⟩, true, 26, 26⟩,
     ⟨⟨299979154, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r2288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1349906194 3869835264 :=
  path (face J) hinv route10r2288 (by decide +kernel)

/-- Row (2,10), `t = 2409 + 6561z`: buyer `1421274898 + 3869835264z`. -/
def route10r2409 : Chain :=
  ⟨⟨1421274898, 3869835264⟩, 16,
    [⟨⟨280745659, 764411904⟩, true, 20, 20⟩,
     ⟨⟨748655092, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨221823730, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r2409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1421274898 3869835264 :=
  path (face J) hinv route10r2409 (by decide +kernel)

/-- Row (2,10), `t = 2608 + 6561z`: buyer `1538649874 + 3869835264z`. -/
def route10r2608 : Chain :=
  ⟨⟨1538649874, 3869835264⟩, 16,
    [⟨⟨540321490, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨303930802, 764411904⟩, false, 20, 20⟩,
     ⟨⟨28493515, 71663616⟩, true, 15, 15⟩,
     ⟨⟨960571540, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r2608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1538649874 3869835264 :=
  path (face J) hinv route10r2608 (by decide +kernel)

/-- Row (2,10), `t = 2785 + 6561z`: buyer `1643048722 + 3869835264z`. -/
def route10r2785 : Chain :=
  ⟨⟨1643048722, 3869835264⟩, 16,
    [⟨⟨1025747227, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r2785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1643048722 3869835264 :=
  path (face J) hinv route10r2785 (by decide +kernel)

/-- Row (2,10), `t = 2825 + 6561z`: buyer `1666641682 + 3869835264z`. -/
def route10r2825 : Chain :=
  ⟨⟨1666641682, 3869835264⟩, 16,
    [⟨⟨1481459275, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨260119090, 603979776⟩, true, 26, 26⟩,
     ⟨⟨390178612, 905969664⟩, false, 25, 25⟩,
     ⟨⟨277773643, 644972544⟩, true, 15, 15⟩,
     ⟨⟨520238098, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r2825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1666641682 3869835264 :=
  path (face J) hinv route10r2825 (by decide +kernel)

/-- Row (2,10), `t = 2845 + 6561z`: buyer `1678438162 + 3869835264z`. -/
def route10r2845 : Chain :=
  ⟨⟨1678438162, 3869835264⟩, 16,
    [⟨⟨1416182194, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨589410379, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨589410226, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨485659, 1119744⟩, true, 9, 9⟩,
     ⟨⟨523920340, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r2845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1678438162 3869835264 :=
  path (face J) hinv route10r2845 (by decide +kernel)

/-- Row (2,10), `t = 2882 + 6561z`: buyer `1700261650 + 3869835264z`. -/
def route10r2882 : Chain :=
  ⟨⟨1700261650, 3869835264⟩, 16,
    [⟨⟨1061464978, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1592197426, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨199024660, 452984832⟩, true, 24, 24⟩,
     ⟨⟨132683122, 301989888⟩, false, 25, 25⟩,
     ⟨⟨377835922, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r2882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1700261650 3869835264 :=
  path (face J) hinv route10r2882 (by decide +kernel)

/-- Row (2,10), `t = 2920 + 6561z`: buyer `1722674962 + 3869835264z`. -/
def route10r2920 : Chain :=
  ⟨⟨1722674962, 3869835264⟩, 16,
    [⟨⟨1453506994, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨268864372, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1209889810, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨191408347, 429981696⟩, false, 16, 16⟩,
     ⟨⟨1209889684, 2717908992⟩, false, 25, 25⟩], 16⟩

theorem row10r2920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1722674962 3869835264 :=
  path (face J) hinv route10r2920 (by decide +kernel)

/-- Row (2,10), `t = 2927 + 6561z`: buyer `1726803730 + 3869835264z`. -/
def route10r2927 : Chain :=
  ⟨⟨1726803730, 3869835264⟩, 16,
    [⟨⟨1456990642, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1078035058, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨47966770, 107495424⟩, true, 14, 14⟩,
     ⟨⟨539017579, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1534936852, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨101065771, 226492416⟩, true, 23, 23⟩,
     ⟨⟨383734162, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r2927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1726803730 3869835264 :=
  path (face J) hinv route10r2927 (by decide +kernel)

/-- Row (2,10), `t = 2945 + 6561z`: buyer `1737420562 + 3869835264z`. -/
def route10r2945 : Chain :=
  ⟨⟨1737420562, 3869835264⟩, 16,
    [⟨⟨1084663099, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨203374324, 452984832⟩, false, 24, 24⟩,
     ⟨⟨203374315, 452984832⟩, true, 24, 24⟩,
     ⟨⟨386093458, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r2945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1737420562 3869835264 :=
  path (face J) hinv route10r2945 (by decide +kernel)

/-- Row (2,10), `t = 3012 + 6561z`: buyer `1776938770 + 3869835264z`. -/
def route10r3012 : Chain :=
  ⟨⟨1776938770, 3869835264⟩, 16,
    [⟨⟨1499292082, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨554667058, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨117000082, 254803968⟩, false, 20, 20⟩,
     ⟨⟨526500370, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨936000667, 2038431744⟩, true, 23, 23⟩], 16⟩

theorem row10r3012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1776938770 3869835264 :=
  path (face J) hinv route10r3012 (by decide +kernel)

/-- Row (2,10), `t = 3044 + 6561z`: buyer `1795813138 + 3869835264z`. -/
def route10r3044 : Chain :=
  ⟨⟨1795813138, 3869835264⟩, 16,
    [⟨⟨1515217330, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨945942715, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨49883698, 107495424⟩, true, 14, 14⟩,
     ⟨⟨299302219, 644972544⟩, false, 15, 15⟩,
     ⟨⟨472971403, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1596278548, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨88682068, 191102976⟩, false, 18, 18⟩,
     ⟨⟨560558260, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨399069586, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r3044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1795813138 3869835264 :=
  path (face J) hinv route10r3044 (by decide +kernel)

/-- Row (2,10), `t = 3051 + 6561z`: buyer `1799941906 + 3869835264z`. -/
def route10r3051 : Chain :=
  ⟨⟨1799941906, 3869835264⟩, 16,
    [⟨⟨1123694866, 2415919104⟩, true, 28, 28⟩], 16⟩

theorem row10r3051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1799941906 3869835264 :=
  path (face J) hinv route10r3051 (by decide +kernel)

/-- Row (2,10), `t = 3057 + 6561z`: buyer `1803480850 + 3869835264z`. -/
def route10r3057 : Chain :=
  ⟨⟨1803480850, 3869835264⟩, 16,
    [⟨⟨356243131, 764411904⟩, true, 20, 20⟩,
     ⟨⟨562952107, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r3057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1803480850 3869835264 :=
  path (face J) hinv route10r3057 (by decide +kernel)

/-- Row (2,10), `t = 3061 + 6561z`: buyer `1805840146 + 3869835264z`. -/
def route10r3061 : Chain :=
  ⟨⟨1805840146, 3869835264⟩, 16,
    [⟨⟨1268299252, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨118903051, 254803968⟩, false, 20, 20⟩,
     ⟨⟨281844244, 603979776⟩, true, 26, 26⟩,
     ⟨⟨9908587, 21233664⟩, false, 18, 18⟩,
     ⟨⟨475612219, 1019215872⟩, false, 22, 22⟩], 16⟩

theorem row10r3061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1805840146 3869835264 :=
  path (face J) hinv route10r3061 (by decide +kernel)

/-- Row (2,10), `t = 3149 + 6561z`: buyer `1857744658 + 3869835264z`. -/
def route10r3149 : Chain :=
  ⟨⟨1857744658, 3869835264⟩, 16,
    [⟨⟨1159780843, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r3149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1857744658 3869835264 :=
  path (face J) hinv route10r3149 (by decide +kernel)

/-- Row (2,10), `t = 3248 + 6561z`: buyer `1916137234 + 3869835264z`. -/
def route10r3248 : Chain :=
  ⟨⟨1916137234, 3869835264⟩, 16,
    [⟨⟨1703233099, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1345764619, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨94624075, 191102976⟩, true, 18, 18⟩,
     ⟨⟨1196235154, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1009323316, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r3248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1916137234 3869835264 :=
  path (face J) hinv route10r3248 (by decide +kernel)

/-- Row (2,10), `t = 3359 + 6561z`: buyer `1981607698 + 3869835264z`. -/
def route10r3359 : Chain :=
  ⟨⟨1981607698, 3869835264⟩, 16,
    [⟨⟨618553963, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨440357266, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r3359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1981607698 3869835264 :=
  path (face J) hinv route10r3359 (by decide +kernel)

/-- Row (2,10), `t = 3381 + 6561z`: buyer `1994583826 + 3869835264z`. -/
def route10r3381 : Chain :=
  ⟨⟨1994583826, 3869835264⟩, 16,
    [⟨⟨1682930098, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨233476660, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1245208852, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1867813291, 3623878656⟩, true, 27, 27⟩], 16⟩

theorem row10r3381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1994583826 3869835264 :=
  path (face J) hinv route10r3381 (by decide +kernel)

/-- Row (2,10), `t = 3411 + 6561z`: buyer `2012278546 + 3869835264z`. -/
def route10r3411 : Chain :=
  ⟨⟨2012278546, 3869835264⟩, 16,
    [⟨⟨1697860018, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1884383371, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨628127803, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨628127794, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r3411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2012278546 3869835264 :=
  path (face J) hinv route10r3411 (by decide +kernel)

/-- Row (2,10), `t = 3449 + 6561z`: buyer `2034691858 + 3869835264z`. -/
def route10r3449 : Chain :=
  ⟨⟨2034691858, 3869835264⟩, 16,
    [⟨⟨965683828, 1836660096⟩, false, 7, 7⟩,
     ⟨⟨635124052, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1860715, 3538944⟩, false, 17, 17⟩,
     ⟨⟨317562004, 603979776⟩, false, 26, 26⟩,
     ⟨⟨452153746, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r3449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2034691858 3869835264 :=
  path (face J) hinv route10r3449 (by decide +kernel)

/-- Row (2,10), `t = 3491 + 6561z`: buyer `2059464466 + 3869835264z`. -/
def route10r3491 : Chain :=
  ⟨⟨2059464466, 3869835264⟩, 16,
    [⟨⟨1830635083, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨642856843, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨101701963, 191102976⟩, true, 18, 18⟩,
     ⟨⟨482142610, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1084820788, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r3491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2059464466 3869835264 :=
  path (face J) hinv route10r3491 (by decide +kernel)

/-- Row (2,10), `t = 3492 + 6561z`: buyer `2060054290 + 3869835264z`. -/
def route10r3492 : Chain :=
  ⟨⟨2060054290, 3869835264⟩, 16,
    [⟨⟨542565739, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨643040875, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r3492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2060054290 3869835264 :=
  path (face J) hinv route10r3492 (by decide +kernel)

/-- Row (2,10), `t = 3530 + 6561z`: buyer `2082467602 + 3869835264z`. -/
def route10r3530 : Chain :=
  ⟨⟨2082467602, 3869835264⟩, 16,
    [⟨⟨1757082034, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1096937659, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨57846322, 107495424⟩, true, 14, 14⟩,
     ⟨⟨274234411, 509607936⟩, false, 21, 21⟩,
     ⟨⟨182822932, 339738624⟩, true, 22, 22⟩,
     ⟨⟨325018612, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1096937803, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨462770578, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r3530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2082467602 3869835264 :=
  path (face J) hinv route10r3530 (by decide +kernel)

/-- Row (2,10), `t = 3719 + 6561z`: buyer `2193944338 + 3869835264z`. -/
def route10r3719 : Chain :=
  ⟨⟨2193944338, 3869835264⟩, 16,
    [⟨⟨1851140530, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨390474955, 688747536⟩, false, 4, 4⟩,
     ⟨⟨2054502964, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨5350267, 9437184⟩, false, 20, 20⟩,
     ⟨⟨2054502676, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨487543186, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r3719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2193944338 3869835264 :=
  path (face J) hinv route10r3719 (by decide +kernel)

/-- Row (2,10), `t = 3735 + 6561z`: buyer `2203381522 + 3869835264z`. -/
def route10r3735 : Chain :=
  ⟨⟨2203381522, 3869835264⟩, 16,
    [⟨⟨580314475, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1375559956, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨425035, 746496⟩, false, 10, 10⟩,
     ⟨⟨1375560235, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r3735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2203381522 3869835264 :=
  path (face J) hinv route10r3735 (by decide +kernel)

/-- Row (2,10), `t = 3790 + 6561z`: buyer `2235821842 + 3869835264z`. -/
def route10r3790 : Chain :=
  ⟨⟨2235821842, 3869835264⟩, 16,
    [⟨⟨1570289140, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨496849330, 859963392⟩, false, 17, 17⟩,
     ⟨⟨697906324, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨646939, 1119744⟩, false, 9, 9⟩,
     ⟨⟨588858427, 1019215872⟩, false, 22, 22⟩], 16⟩

theorem row10r3790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2235821842 3869835264 :=
  path (face J) hinv route10r3790 (by decide +kernel)

/-- Row (2,10), `t = 3912 + 6561z`: buyer `2307780370 + 3869835264z`. -/
def route10r3912 : Chain :=
  ⟨⟨2307780370, 3869835264⟩, 16,
    [⟨⟨1367573554, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨9497035, 15925248⟩, true, 16, 16⟩,
     ⟨⟨341893396, 573308928⟩, false, 18, 18⟩,
     ⟨⟨1440735922, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r3912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2307780370 3869835264 :=
  path (face J) hinv route10r3912 (by decide +kernel)

/-- Row (2,10), `t = 4170 + 6561z`: buyer `2459954962 + 3869835264z`. -/
def route10r4170 : Chain :=
  ⟨⟨2459954962, 3869835264⟩, 16,
    [⟨⟨971834059, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨1535737771, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r4170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2459954962 3869835264 :=
  path (face J) hinv route10r4170 (by decide +kernel)

/-- Row (2,10), `t = 4187 + 6561z`: buyer `2469981970 + 3869835264z`. -/
def route10r4187 : Chain :=
  ⟨⟨2469981970, 3869835264⟩, 16,
    [⟨⟨1541997586, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨68610610, 107495424⟩, false, 14, 14⟩,
     ⟨⟨975795346, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨548884882, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2469981970 3869835264 :=
  path (face J) hinv route10r4187 (by decide +kernel)

/-- Row (2,10), `t = 4196 + 6561z`: buyer `2475290386 + 3869835264z`. -/
def route10r4196 : Chain :=
  ⟨⟨2475290386, 3869835264⟩, 16,
    [⟨⟨1545311602, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨68758066, 107495424⟩, false, 14, 14⟩,
     ⟨⟨386327899, 603979776⟩, true, 26, 26⟩,
     ⟨⟨550064530, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2475290386 3869835264 :=
  path (face J) hinv route10r4196 (by decide +kernel)

/-- Row (2,10), `t = 4214 + 6561z`: buyer `2485907218 + 3869835264z`. -/
def route10r4214 : Chain :=
  ⟨⟨2485907218, 3869835264⟩, 16,
    [⟨⟨1551939634, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨552423826, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2485907218 3869835264 :=
  path (face J) hinv route10r4214 (by decide +kernel)

/-- Row (2,10), `t = 4220 + 6561z`: buyer `2489446162 + 3869835264z`. -/
def route10r4220 : Chain :=
  ⟨⟨2489446162, 3869835264⟩, 16,
    [⟨⟨2212841035, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨5122315, 7962624⟩, true, 15, 15⟩,
     ⟨⟨1966969684, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2212840882, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨368806834, 573308928⟩, true, 18, 18⟩,
     ⟨⟨777074491, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r4220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2489446162 3869835264 :=
  path (face J) hinv route10r4220 (by decide +kernel)

/-- Row (2,10), `t = 4223 + 6561z`: buyer `2491215634 + 3869835264z`. -/
def route10r4223 : Chain :=
  ⟨⟨2491215634, 3869835264⟩, 16,
    [⟨⟨1182354292, 1836660096⟩, false, 7, 7⟩,
     ⟨⟨1555253650, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1968368050, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2214414100, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨437414932, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2432827, 3779136⟩, true, 6, 6⟩,
     ⟨⟨553603474, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2491215634 3869835264 :=
  path (face J) hinv route10r4223 (by decide +kernel)

/-- Row (2,10), `t = 4241 + 6561z`: buyer `2501832466 + 3869835264z`. -/
def route10r4241 : Chain :=
  ⟨⟨2501832466, 3869835264⟩, 16,
    [⟨⟨1561881691, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨555962770, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2501832466 3869835264 :=
  path (face J) hinv route10r4241 (by decide +kernel)

/-- Row (2,10), `t = 4301 + 6561z`: buyer `2537221906 + 3869835264z`. -/
def route10r4301 : Chain :=
  ⟨⟨2537221906, 3869835264⟩, 16,
    [⟨⟨2255308363, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨148497643, 226492416⟩, true, 23, 23⟩,
     ⟨⟨62647444, 95551488⟩, true, 17, 17⟩,
     ⟨⟨222746770, 339738624⟩, false, 22, 22⟩,
     ⟨⟨27843346, 42467328⟩, true, 19, 19⟩,
     ⟨⟨74248948, 113246208⟩, true, 22, 22⟩,
     ⟨⟨791987572, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r4301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2537221906 3869835264 :=
  path (face J) hinv route10r4301 (by decide +kernel)

/-- Row (2,10), `t = 4583 + 6561z`: buyer `2703552274 + 3869835264z`. -/
def route10r4583 : Chain :=
  ⟨⟨2703552274, 3869835264⟩, 16,
    [⟨⟨2531721556, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨4944754, 7077888⟩, false, 18, 18⟩,
     ⟨⟨843906772, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨600789394, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2703552274 3869835264 :=
  path (face J) hinv route10r4583 (by decide +kernel)

/-- Row (2,10), `t = 4601 + 6561z`: buyer `2714169106 + 3869835264z`. -/
def route10r4601 : Chain :=
  ⟨⟨2714169106, 3869835264⟩, 16,
    [⟨⟨2290080178, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨847221202, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨603148690, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2714169106 3869835264 :=
  path (face J) hinv route10r4601 (by decide +kernel)

/-- Row (2,10), `t = 4650 + 6561z`: buyer `2743070482 + 3869835264z`. -/
def route10r4650 : Chain :=
  ⟨⟨2743070482, 3869835264⟩, 16,
    [⟨⟨2314465714, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1712485387, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨203190418, 286654464⟩, true, 17, 17⟩,
     ⟨⟨26757586, 37748736⟩, true, 22, 22⟩,
     ⟨⟨1712485396, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r4650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2743070482 3869835264 :=
  path (face J) hinv route10r4650 (by decide +kernel)

/-- Row (2,10), `t = 4660 + 6561z`: buyer `2748968722 + 3869835264z`. -/
def route10r4660 : Chain :=
  ⟨⟨2748968722, 3869835264⟩, 16,
    [⟨⟨2319442354, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨429041908, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1930688596, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨2172024667, 3057647616⟩, true, 22, 22⟩], 16⟩

theorem row10r4660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2748968722 3869835264 :=
  path (face J) hinv route10r4660 (by decide +kernel)

/-- Row (2,10), `t = 4710 + 6561z`: buyer `2778459922 + 3869835264z`. -/
def route10r4710 : Chain :=
  ⟨⟨2778459922, 3869835264⟩, 16,
    [⟨⟨2344325554, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨823247380, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨54205588, 75497472⟩, true, 23, 23⟩,
     ⟨⟨1734579028, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨487850347, 679477248⟩, false, 23, 23⟩,
     ⟨⟨975700603, 1358954496⟩, false, 24, 24⟩], 16⟩

theorem row10r4710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2778459922 3869835264 :=
  path (face J) hinv route10r4710 (by decide +kernel)

/-- Row (2,10), `t = 4827 + 6561z`: buyer `2847469330 + 3869835264z`. -/
def route10r4827 : Chain :=
  ⟨⟨2847469330, 3869835264⟩, 16,
    [⟨⟨1777661083, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r4827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2847469330 3869835264 :=
  path (face J) hinv route10r4827 (by decide +kernel)

/-- Row (2,10), `t = 4903 + 6561z`: buyer `2892295954 + 3869835264z`. -/
def route10r4903 : Chain :=
  ⟨⟨2892295954, 3869835264⟩, 16,
    [⟨⟨2440374706, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨507837970, 679477248⟩, true, 23, 23⟩,
     ⟨⟨902823058, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨2285270875, 3057647616⟩, true, 22, 22⟩], 16⟩

theorem row10r4903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2892295954 3869835264 :=
  path (face J) hinv route10r4903 (by decide +kernel)

/-- Row (2,10), `t = 4925 + 6561z`: buyer `2905272082 + 3869835264z`. -/
def route10r4925 : Chain :=
  ⟨⟨2905272082, 3869835264⟩, 16,
    [⟨⟨1813747060, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨453436786, 603979776⟩, false, 26, 26⟩,
     ⟨⟨680155147, 905969664⟩, false, 25, 25⟩,
     ⟨⟨645616018, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2905272082 3869835264 :=
  path (face J) hinv route10r4925 (by decide +kernel)

/-- Row (2,10), `t = 4934 + 6561z`: buyer `2910580498 + 3869835264z`. -/
def route10r4934 : Chain :=
  ⟨⟨2910580498, 3869835264⟩, 16,
    [⟨⟨1817061076, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨28391563, 37748736⟩, true, 22, 22⟩,
     ⟨⟨17966539, 23887872⟩, true, 15, 15⟩,
     ⟨⟨646795666, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2910580498 3869835264 :=
  path (face J) hinv route10r4934 (by decide +kernel)

/-- Row (2,10), `t = 4952 + 6561z`: buyer `2921197330 + 3869835264z`. -/
def route10r4952 : Chain :=
  ⟨⟨2921197330, 3869835264⟩, 16,
    [⟨⟨1823689108, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨683883442, 905969664⟩, false, 25, 25⟩,
     ⟨⟨455922235, 603979776⟩, true, 26, 26⟩,
     ⟨⟨649154962, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2921197330 3869835264 :=
  path (face J) hinv route10r4952 (by decide +kernel)

/-- Row (2,10), `t = 4961 + 6561z`: buyer `2926505746 + 3869835264z`. -/
def route10r4961 : Chain :=
  ⟨⟨2926505746, 3869835264⟩, 16,
    [⟨⟨1388947060, 1836660096⟩, false, 7, 7⟩,
     ⟨⟨1827003124, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨81291826, 107495424⟩, false, 14, 14⟩,
     ⟨⟨2740504690, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨650334610, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2926505746 3869835264 :=
  path (face J) hinv route10r4961 (by decide +kernel)

/-- Row (2,10), `t = 4970 + 6561z`: buyer `2931814162 + 3869835264z`. -/
def route10r4970 : Chain :=
  ⟨⟨2931814162, 3869835264⟩, 16,
    [⟨⟨2473718194, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1830317140, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1787419, 2359296⟩, false, 18, 18⟩,
     ⟨⟨6032539, 7962624⟩, false, 15, 15⟩,
     ⟨⟨651514258, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r4970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2931814162 3869835264 :=
  path (face J) hinv route10r4970 (by decide +kernel)

/-- Row (2,10), `t = 5227 + 6561z`: buyer `3083398930 + 3869835264z`. -/
def route10r5227 : Chain :=
  ⟨⟨3083398930, 3869835264⟩, 16,
    [⟨⟨1924950772, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2887426324, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨203022100, 254803968⟩, false, 20, 20⟩,
     ⟨⟨721856539, 905969664⟩, false, 25, 25⟩], 16⟩

theorem row10r5227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3083398930 3869835264 :=
  path (face J) hinv route10r5227 (by decide +kernel)

/-- Row (2,10), `t = 5231 + 6561z`: buyer `3085758226 + 3869835264z`. -/
def route10r5231 : Chain :=
  ⟨⟨3085758226, 3869835264⟩, 16,
    [⟨⟨2603608498, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1625419963, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨85715506, 107495424⟩, true, 14, 14⟩,
     ⟨⟨481605940, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1625420116, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨685724050, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3085758226 3869835264 :=
  path (face J) hinv route10r5231 (by decide +kernel)

/-- Row (2,10), `t = 5248 + 6561z`: buyer `3095785234 + 3869835264z`. -/
def route10r5248 : Chain :=
  ⟨⟨3095785234, 3869835264⟩, 16,
    [⟨⟨2174268916, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1932683572, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨895771, 1119744⟩, false, 9, 9⟩,
     ⟨⟨815350843, 1019215872⟩, false, 22, 22⟩], 16⟩

theorem row10r5248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3095785234 3869835264 :=
  path (face J) hinv route10r5248 (by decide +kernel)

/-- Row (2,10), `t = 5420 + 6561z`: buyer `3197234962 + 3869835264z`. -/
def route10r5420 : Chain :=
  ⟨⟨3197234962, 3869835264⟩, 16,
    [⟨⟨2697666994, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨2994027058, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨88812082, 107495424⟩, true, 14, 14⟩,
     ⟨⟨249502267, 301989888⟩, true, 25, 25⟩,
     ⟨⟨8771563, 10616832⟩, false, 17, 17⟩,
     ⟨⟨710496658, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3197234962 3869835264 :=
  path (face J) hinv route10r5420 (by decide +kernel)

/-- Row (2,10), `t = 5435 + 6561z`: buyer `3206082322 + 3869835264z`. -/
def route10r5435 : Chain :=
  ⟨⟨3206082322, 3869835264⟩, 16,
    [⟨⟨2849850955, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨46911124, 56623104⟩, true, 21, 21⟩,
     ⟨⟨15637042, 18874368⟩, false, 21, 21⟩,
     ⟨⟨1688800564, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r5435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3206082322 3869835264 :=
  path (face J) hinv route10r5435 (by decide +kernel)

/-- Row (2,10), `t = 5501 + 6561z`: buyer `3245010706 + 3869835264z`. -/
def route10r5501 : Chain :=
  ⟨⟨3245010706, 3869835264⟩, 16,
    [⟨⟨506461051, 603979776⟩, true, 26, 26⟩,
     ⟨⟨721113490, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3245010706 3869835264 :=
  path (face J) hinv route10r5501 (by decide +kernel)

/-- Row (2,10), `t = 5511 + 6561z`: buyer `3250908946 + 3869835264z`. -/
def route10r5511 : Chain :=
  ⟨⟨3250908946, 3869835264⟩, 16,
    [⟨⟨2029526452, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1141608628, 1358954496⟩, false, 24, 24⟩], 16⟩

theorem row10r5511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3250908946 3869835264 :=
  path (face J) hinv route10r5511 (by decide +kernel)

/-- Row (2,10), `t = 5528 + 6561z`: buyer `3260935954 + 3869835264z`. -/
def route10r5528 : Chain :=
  ⟨⟨3260935954, 3869835264⟩, 16,
    [⟨⟨2035786258, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨724652434, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3260935954 3869835264 :=
  path (face J) hinv route10r5528 (by decide +kernel)

/-- Row (2,10), `t = 5546 + 6561z`: buyer `3271552786 + 3869835264z`. -/
def route10r5546 : Chain :=
  ⟨⟨3271552786, 3869835264⟩, 16,
    [⟨⟨2760372658, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨2297716075, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨90876466, 107495424⟩, true, 14, 14⟩,
     ⟨⟨574429042, 679477248⟩, true, 23, 23⟩,
     ⟨⟨2908047124, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1893259, 2239488⟩, false, 10, 10⟩,
     ⟨⟨430821595, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1021206772, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨727011730, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3271552786 3869835264 :=
  path (face J) hinv route10r5546 (by decide +kernel)

/-- Row (2,10), `t = 5663 + 6561z`: buyer `3340562194 + 3869835264z`. -/
def route10r5663 : Chain :=
  ⟨⟨3340562194, 3869835264⟩, 16,
    [⟨⟨521374132, 603979776⟩, true, 26, 26⟩,
     ⟨⟨97757650, 113246208⟩, false, 22, 22⟩,
     ⟨⟨742347154, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3340562194 3869835264 :=
  path (face J) hinv route10r5663 (by decide +kernel)

/-- Row (2,10), `t = 5678 + 6561z`: buyer `3349409554 + 3869835264z`. -/
def route10r5678 : Chain :=
  ⟨⟨3349409554, 3869835264⟩, 16,
    [⟨⟨2977252939, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1045509652, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨18378100, 21233664⟩, true, 18, 18⟩,
     ⟨⟨24504139, 28311552⟩, false, 20, 20⟩,
     ⟨⟨1764298036, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r5678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3349409554 3869835264 :=
  path (face J) hinv route10r5678 (by decide +kernel)

/-- Row (2,10), `t = 5717 + 6561z`: buyer `3372412690 + 3869835264z`. -/
def route10r5717 : Chain :=
  ⟨⟨3372412690, 3869835264⟩, 16,
    [⟨⟨2845473202, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1776414907, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨93678130, 107495424⟩, true, 14, 14⟩,
     ⟨⟨444103723, 509607936⟩, false, 21, 21⟩,
     ⟨⟨296069140, 339738624⟩, true, 22, 22⟩,
     ⟨⟨526345138, 603979776⟩, false, 26, 26⟩,
     ⟨⟨749425042, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3372412690 3869835264 :=
  path (face J) hinv route10r5717 (by decide +kernel)

/-- Row (2,10), `t = 5739 + 6561z`: buyer `3385388818 + 3869835264z`. -/
def route10r5739 : Chain :=
  ⟨⟨3385388818, 3869835264⟩, 16,
    [⟨⟨2674875115, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨1056740779, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨10448731, 11943936⟩, true, 14, 14⟩,
     ⟨⟨594416692, 679477248⟩, false, 23, 23⟩], 16⟩

theorem row10r5739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3385388818 3869835264 :=
  path (face J) hinv route10r5739 (by decide +kernel)

/-- Row (2,10), `t = 5796 + 6561z`: buyer `3419008786 + 3869835264z`. -/
def route10r5796 : Chain :=
  ⟨⟨3419008786, 3869835264⟩, 16,
    [⟨⟨2401279147, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨266808754, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1067235220, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨100053298, 113246208⟩, true, 22, 22⟩,
     ⟨⟨533617588, 603979776⟩, false, 26, 26⟩], 16⟩

theorem row10r5796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3419008786 3869835264 :=
  path (face J) hinv route10r5796 (by decide +kernel)

/-- Row (2,10), `t = 5813 + 6561z`: buyer `3429035794 + 3869835264z`. -/
def route10r5813 : Chain :=
  ⟨⟨3429035794, 3869835264⟩, 16,
    [⟨⟨3048031819, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨28222507, 31850496⟩, false, 17, 17⟩,
     ⟨⟨301039732, 339738624⟩, false, 22, 22⟩,
     ⟨⟨1070363476, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2140730164, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r5813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3429035794 3869835264 :=
  path (face J) hinv route10r5813 (by decide +kernel)

/-- Row (2,10), `t = 5830 + 6561z`: buyer `3439062802 + 3869835264z`. -/
def route10r5830 : Chain :=
  ⟨⟨3439062802, 3869835264⟩, 16,
    [⟨⟨2901709234, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨268373746, 301989888⟩, true, 25, 25⟩,
     ⟨⟨905761396, 1019215872⟩, false, 22, 22⟩], 16⟩

theorem row10r5830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3439062802 3869835264 :=
  path (face J) hinv route10r5830 (by decide +kernel)

/-- Row (2,10), `t = 5848 + 6561z`: buyer `3449679634 + 3869835264z`. -/
def route10r5848 : Chain :=
  ⟨⟨3449679634, 3869835264⟩, 16,
    [⟨⟨2153618011, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r5848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3449679634 3869835264 :=
  path (face J) hinv route10r5848 (by decide +kernel)

/-- Row (2,10), `t = 5906 + 6561z`: buyer `3483889426 + 3869835264z`. -/
def route10r5906 : Chain :=
  ⟨⟨3483889426, 3869835264⟩, 16,
    [⟨⟨2939531698, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨620057467, 688747536⟩, false, 4, 4⟩,
     ⟨⟨3262462516, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨543743803, 603979776⟩, false, 26, 26⟩,
     ⟨⟨21505492, 23887872⟩, true, 15, 15⟩,
     ⟨⟨543743794, 603979776⟩, false, 26, 26⟩,
     ⟨⟨774197650, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3483889426 3869835264 :=
  path (face J) hinv route10r5906 (by decide +kernel)

/-- Row (2,10), `t = 5977 + 6561z`: buyer `3525766930 + 3869835264z`. -/
def route10r5977 : Chain :=
  ⟨⟨3525766930, 3869835264⟩, 16,
    [⟨⟨2476258804, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨232149259, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1100559403, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨928597051, 1019215872⟩, false, 22, 22⟩], 16⟩

theorem row10r5977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3525766930 3869835264 :=
  path (face J) hinv route10r5977 (by decide +kernel)

/-- Row (2,10), `t = 5987 + 6561z`: buyer `3531665170 + 3869835264z`. -/
def route10r5987 : Chain :=
  ⟨⟨3531665170, 3869835264⟩, 16,
    [⟨⟨2979842482, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1240200658, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1102400587, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2480401684, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨21800395, 23887872⟩, true, 15, 15⟩,
     ⟨⟨784814482, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r5987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3531665170 3869835264 :=
  path (face J) hinv route10r5987 (by decide +kernel)

/-- Row (2,10), `t = 6106 + 6561z`: buyer `3601854226 + 3869835264z`. -/
def route10r6106 : Chain :=
  ⟨⟨3601854226, 3869835264⟩, 16,
    [⟨⟨3039064498, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨2248619851, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2248619860, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r6106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3601854226 3869835264 :=
  path (face J) hinv route10r6106 (by decide +kernel)

/-- Row (2,10), `t = 6120 + 6561z`: buyer `3610111762 + 3869835264z`. -/
def route10r6120 : Chain :=
  ⟨⟨3610111762, 3869835264⟩, 16,
    [⟨⟨3046031794, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨1426216987, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨3380662450, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨14856427, 15925248⟩, true, 16, 16⟩,
     ⟨⟨1126887499, 1207959552⟩, false, 27, 27⟩], 16⟩

theorem row10r6120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3610111762 3869835264 :=
  path (face J) hinv route10r6120 (by decide +kernel)

/-- Row (2,10), `t = 6172 + 6561z`: buyer `3640782610 + 3869835264z`. -/
def route10r6172 : Chain :=
  ⟨⟨3640782610, 3869835264⟩, 16,
    [⟨⟨1136461330, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨67421899, 71663616⟩, false, 15, 15⟩,
     ⟨⟨719166898, 764411904⟩, true, 20, 20⟩,
     ⟨⟨59930578, 63700992⟩, true, 18, 18⟩,
     ⟨⟨3409383988, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r6172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3640782610 3869835264 :=
  path (face J) hinv route10r6172 (by decide +kernel)

/-- Row (2,10), `t = 6266 + 6561z`: buyer `3696226066 + 3869835264z`. -/
def route10r6266 : Chain :=
  ⟨⟨3696226066, 3869835264⟩, 16,
    [⟨⟨2307535732, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨648994420, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1730651698, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨821383570, 859963392⟩, false, 17, 17⟩], 16⟩

theorem row10r6266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3696226066 3869835264 :=
  path (face J) hinv route10r6266 (by decide +kernel)

/-- Row (2,10), `t = 6309 + 6561z`: buyer `3721588498 + 3869835264z`. -/
def route10r6309 : Chain :=
  ⟨⟨3721588498, 3869835264⟩, 16,
    [⟨⟨1306895275, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨3485053810, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨245042866, 254803968⟩, false, 20, 20⟩,
     ⟨⟨54453970, 56623104⟩, true, 21, 21⟩,
     ⟨⟨290421172, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r6309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3721588498 3869835264 :=
  path (face J) hinv route10r6309 (by decide +kernel)

/-- Row (2,10), `t = 6317 + 6561z`: buyer `3726307090 + 3869835264z`. -/
def route10r6317 : Chain :=
  ⟨⟨3726307090, 3869835264⟩, 16,
    [⟨⟨3312272971, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨1863153586, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨581578804, 603979776⟩, true, 26, 26⟩,
     ⟨⟨11500948, 11943936⟩, false, 14, 14⟩,
     ⟨⟨3489472756, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r6317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3726307090 3869835264 :=
  path (face J) hinv route10r6317 (by decide +kernel)

/-- Row (2,10), `t = 6386 + 6561z`: buyer `3767004946 + 3869835264z`. -/
def route10r6386 : Chain :=
  ⟨⟨3767004946, 3869835264⟩, 16,
    [⟨⟨3178410418, 3265173504⟩, false, 11, 11⟩,
     ⟨⟨881895988, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1175861323, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1322843986, 1358954496⟩, false, 24, 24⟩], 16⟩

theorem row10r6386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3767004946 3869835264 :=
  path (face J) hinv route10r6386 (by decide +kernel)

/-- Row (2,10), `t = 6407 + 6561z`: buyer `3779391250 + 3869835264z`. -/
def route10r6407 : Chain :=
  ⟨⟨3779391250, 3869835264⟩, 16,
    [⟨⟨3359458891, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2359455346, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨589863835, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1990790452, 2038431744⟩, false, 23, 23⟩], 16⟩

theorem row10r6407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3779391250 3869835264 :=
  path (face J) hinv route10r6407 (by decide +kernel)

/-- Row (2,10), `t = 6434 + 6561z`: buyer `3795316498 + 3869835264z`. -/
def route10r6434 : Chain :=
  ⟨⟨3795316498, 3869835264⟩, 16,
    [⟨⟨3373614667, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨2369397403, 2415919104⟩, true, 28, 28⟩], 16⟩

theorem row10r6434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3795316498 3869835264 :=
  path (face J) hinv route10r6434 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row10
