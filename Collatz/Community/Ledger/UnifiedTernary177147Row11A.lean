import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,11) part A: 1005 of 2009 new classes

Formalizes part A of the 2009 new exact face-price Bottom-helper
paths of n-e57ab50f6f on row (2,11) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 1005 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 11285 mod-59049
classes, whose 33855 lifts are excluded; parents 1016, 1489, 7605, 10178, 11951, 15407, 15688, 16741, 22117, 23534, 24909, 28243, 28754, 29568, 29769, 34756, 37596, 40382, 48437, 48601, 49049, 51317, 52586, 53918 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row11A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,11), `t = 16 + 177147z`: buyer `18968338 + 208971104256z`. -/
def route11r16 : Chain :=
  ⟨⟨18968338, 208971104256⟩, 17,
    [⟨⟨16004530, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14034763, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3947284, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨14034772, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r16_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18968338 208971104256 :=
  path (face J) hinv route11r16 (by decide +kernel)

/-- Row (2,11), `t = 52 + 177147z`: buyer `61435666 + 208971104256z`. -/
def route11r52 : Chain :=
  ⟨⟨61435666, 208971104256⟩, 17,
    [⟨⟨45456571, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r52_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61435666 208971104256 :=
  path (face J) hinv route11r52 (by decide +kernel)

/-- Row (2,11), `t = 55 + 177147z`: buyer `64974610 + 208971104256z`. -/
def route11r55 : Chain :=
  ⟨⟨64974610, 208971104256⟩, 17,
    [⟨⟨51337963, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨60844978, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨54084466, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨12018763, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r55_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64974610 208971104256 :=
  path (face J) hinv route11r55 (by decide +kernel)

/-- Row (2,11), `t = 103 + 177147z`: buyer `121597714 + 208971104256z`. -/
def route11r103 : Chain :=
  ⟨⟨121597714, 208971104256⟩, 17,
    [⟨⟨67478068, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨11246482, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨44985394, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121597714 208971104256 :=
  path (face J) hinv route11r103 (by decide +kernel)

/-- Row (2,11), `t = 177 + 177147z`: buyer `208891666 + 208971104256z`. -/
def route11r177 : Chain :=
  ⟨⟨208891666, 208971104256⟩, 17,
    [⟨⟨65205019, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨859636, 859963392⟩, true, 17, 17⟩,
     ⟨⟨154560043, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208891666 208971104256 :=
  path (face J) hinv route11r177 (by decide +kernel)

/-- Row (2,11), `t = 289 + 177147z`: buyer `341012242 + 208971104256z`. -/
def route11r289 : Chain :=
  ⟨⟨341012242, 208971104256⟩, 17,
    [⟨⟨202081330, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨131563, 80621568⟩, true, 12, 12⟩,
     ⟨⟨252316756, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 341012242 208971104256 :=
  path (face J) hinv route11r289 (by decide +kernel)

/-- Row (2,11), `t = 325 + 177147z`: buyer `383479570 + 208971104256z`. -/
def route11r325 : Chain :=
  ⟨⟨383479570, 208971104256⟩, 17,
    [⟨⟨323560882, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨159602932, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨212804146, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨283738555, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383479570 208971104256 :=
  path (face J) hinv route11r325 (by decide +kernel)

/-- Row (2,11), `t = 352 + 177147z`: buyer `415330066 + 208971104256z`. -/
def route11r352 : Chain :=
  ⟨⟨415330066, 208971104256⟩, 17,
    [⟨⟨38413108, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨97233202, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨27346834, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨123060754, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨218774683, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 415330066 208971104256 :=
  path (face J) hinv route11r352 (by decide +kernel)

/-- Row (2,11), `t = 411 + 177147z`: buyer `484929298 + 208971104256z`. -/
def route11r411 : Chain :=
  ⟨⟨484929298, 208971104256⟩, 17,
    [⟨⟨230151988, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨127718002, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2245042, 967458816⟩, true, 14, 14⟩,
     ⟨⟨100913266, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨89700436, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 484929298 208971104256 :=
  path (face J) hinv route11r411 (by decide +kernel)

/-- Row (2,11), `t = 663 + 177147z`: buyer `782200594 + 208971104256z`. -/
def route11r663 : Chain :=
  ⟨⟨782200594, 208971104256⟩, 17,
    [⟨⟨122080987, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨578754379, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨289377172, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 782200594 208971104256 :=
  path (face J) hinv route11r663 (by decide +kernel)

/-- Row (2,11), `t = 712 + 177147z`: buyer `840003346 + 208971104256z`. -/
def route11r712 : Chain :=
  ⟨⟨840003346, 208971104256⟩, 17,
    [⟨⟨708752818, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨110617723, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨310761451, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 840003346 208971104256 :=
  path (face J) hinv route11r712 (by decide +kernel)

/-- Row (2,11), `t = 735 + 177147z`: buyer `867135250 + 208971104256z`. -/
def route11r735 : Chain :=
  ⟨⟨867135250, 208971104256⟩, 17,
    [⟨⟨80199739, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨228381364, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨360899083, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨4014514, 967458816⟩, false, 14, 14⟩,
     ⟨⟨320798971, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r735_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 867135250 208971104256 :=
  path (face J) hinv route11r735 (by decide +kernel)

/-- Row (2,11), `t = 781 + 177147z`: buyer `921399058 + 208971104256z`. -/
def route11r781 : Chain :=
  ⟨⟨921399058, 208971104256⟩, 17,
    [⟨⟨340874011, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 921399058 208971104256 :=
  path (face J) hinv route11r781 (by decide +kernel)

/-- Row (2,11), `t = 789 + 177147z`: buyer `930836242 + 208971104256z`. -/
def route11r789 : Chain :=
  ⟨⟨930836242, 208971104256⟩, 17,
    [⟨⟨785393074, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨688730635, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨367737778, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨245158516, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 930836242 208971104256 :=
  path (face J) hinv route11r789 (by decide +kernel)

/-- Row (2,11), `t = 828 + 177147z`: buyer `976842514 + 208971104256z`. -/
def route11r828 : Chain :=
  ⟨⟨976842514, 208971104256⟩, 17,
    [⟨⟨914756914, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨171516916, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨722770930, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 976842514 208971104256 :=
  path (face J) hinv route11r828 (by decide +kernel)

/-- Row (2,11), `t = 848 + 177147z`: buyer `1000435474 + 208971104256z`. -/
def route11r848 : Chain :=
  ⟨⟨1000435474, 208971104256⟩, 17,
    [⟨⟨889275979, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨740227483, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1000435474 208971104256 :=
  path (face J) hinv route11r848 (by decide +kernel)

/-- Row (2,11), `t = 935 + 177147z`: buyer `1103064850 + 208971104256z`. -/
def route11r935 : Chain :=
  ⟨⟨1103064850, 208971104256⟩, 17,
    [⟨⟨459091954, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨51010219, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨459091531, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨245125522, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1103064850 208971104256 :=
  path (face J) hinv route11r935 (by decide +kernel)

/-- Row (2,11), `t = 1016 + 177147z`: buyer `1198616338 + 208971104256z`. -/
def route11r1016 : Chain :=
  ⟨⟨1198616338, 208971104256⟩, 17,
    [⟨⟨997720372, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨443431378, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨266359186, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r1016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1198616338 208971104256 :=
  path (face J) hinv route11r1016 (by decide +kernel)

/-- Row (2,11), `t = 1054 + 177147z`: buyer `1243442962 + 208971104256z`. -/
def route11r1054 : Chain :=
  ⟨⟨1243442962, 208971104256⟩, 17,
    [⟨⟨776275291, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨172505611, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨218327410, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨145551547, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨61404562, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨460015003, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r1054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1243442962 208971104256 :=
  path (face J) hinv route11r1054 (by decide +kernel)

/-- Row (2,11), `t = 1117 + 177147z`: buyer `1317760786 + 208971104256z`. -/
def route11r1117 : Chain :=
  ⟨⟨1317760786, 208971104256⟩, 17,
    [⟨⟨548447698, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨487509067, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2142379, 339738624⟩, false, 22, 22⟩,
     ⟨⟨487509076, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨925505515, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r1117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1317760786 208971104256 :=
  path (face J) hinv route11r1117 (by decide +kernel)

/-- Row (2,11), `t = 1121 + 177147z`: buyer `1322479378 + 208971104256z`. -/
def route11r1121 : Chain :=
  ⟨⟨1322479378, 208971104256⟩, 17,
    [⟨⟨366941035, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨122313682, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨550411570, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨978509467, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r1121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1322479378 208971104256 :=
  path (face J) hinv route11r1121 (by decide +kernel)

/-- Row (2,11), `t = 1312 + 177147z`: buyer `1547792146 + 208971104256z`. -/
def route11r1312 : Chain :=
  ⟨⟨1547792146, 208971104256⟩, 17,
    [⟨⟨241569748, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨429457339, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨161046379, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨362354635, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨1145219572, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r1312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1547792146 208971104256 :=
  path (face J) hinv route11r1312 (by decide +kernel)

/-- Row (2,11), `t = 1335 + 177147z`: buyer `1574924050 + 208971104256z`. -/
def route11r1335 : Chain :=
  ⟨⟨1574924050, 208971104256⟩, 17,
    [⟨⟨1328842162, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨1165294603, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1165294612, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r1335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1574924050 208971104256 :=
  path (face J) hinv route11r1335 (by decide +kernel)

/-- Row (2,11), `t = 1338 + 177147z`: buyer `1578462994 + 208971104256z`. -/
def route11r1338 : Chain :=
  ⟨⟨1578462994, 208971104256⟩, 17,
    [⟨⟨583956532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨38974411, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨184767499, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨1247180635, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r1338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1578462994 208971104256 :=
  path (face J) hinv route11r1338 (by decide +kernel)

/-- Row (2,11), `t = 1381 + 177147z`: buyer `1629187858 + 208971104256z`. -/
def route11r1381 : Chain :=
  ⟨⟨1629187858, 208971104256⟩, 17,
    [⟨⟨1374627250, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨1205444683, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1205444692, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r1381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1629187858 208971104256 :=
  path (face J) hinv route11r1381 (by decide +kernel)

/-- Row (2,11), `t = 1430 + 177147z`: buyer `1686990610 + 208971104256z`. -/
def route11r1430 : Chain :=
  ⟨⟨1686990610, 208971104256⟩, 17,
    [⟨⟨624106603, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1499547124, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨1579769803, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨21941236, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨374886802, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r1430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1686990610 208971104256 :=
  path (face J) hinv route11r1430 (by decide +kernel)

/-- Row (2,11), `t = 1489 + 177147z`: buyer `1756589842 + 208971104256z`. -/
def route11r1489 : Chain :=
  ⟨⟨1756589842, 208971104256⟩, 17,
    [⟨⟨1482122674, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨925281883, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨731086939, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨1644945652, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨81231922, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨487391284, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r1489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1756589842 208971104256 :=
  path (face J) hinv route11r1489 (by decide +kernel)

/-- Row (2,11), `t = 1631 + 177147z`: buyer `1924099858 + 208971104256z`. -/
def route11r1631 : Chain :=
  ⟨⟨1924099858, 208971104256⟩, 17,
    [⟨⟨1710310987, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨15836203, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨400402324, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1423651636, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r1631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1924099858 208971104256 :=
  path (face J) hinv route11r1631 (by decide +kernel)

/-- Row (2,11), `t = 1804 + 177147z`: buyer `2128178962 + 208971104256z`. -/
def route11r1804 : Chain :=
  ⟨⟨2128178962, 208971104256⟩, 17,
    [⟨⟨420381019, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨99758386, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨664305778, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨787325419, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r1804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2128178962 208971104256 :=
  path (face J) hinv route11r1804 (by decide +kernel)

/-- Row (2,11), `t = 2167 + 177147z`: buyer `2556391186 + 208971104256z`. -/
def route11r2167 : Chain :=
  ⟨⟨2556391186, 208971104256⟩, 17,
    [⟨⟨2156955058, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨673288210, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1891487323, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r2167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2556391186 208971104256 :=
  path (face J) hinv route11r2167 (by decide +kernel)

/-- Row (2,11), `t = 2434 + 177147z`: buyer `2871357202 + 208971104256z`. -/
def route11r2434 : Chain :=
  ⟨⟨2871357202, 208971104256⟩, 17,
    [⟨⟨2422707634, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨1792574155, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨189060562, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨132783220, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1792574164, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r2434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2871357202 208971104256 :=
  path (face J) hinv route11r2434 (by decide +kernel)

/-- Row (2,11), `t = 2486 + 177147z`: buyer `2932698898 + 208971104256z`. -/
def route11r2486 : Chain :=
  ⟨⟨2932698898, 208971104256⟩, 17,
    [⟨⟨2169919387, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r2486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2932698898 208971104256 :=
  path (face J) hinv route11r2486 (by decide +kernel)

/-- Row (2,11), `t = 2490 + 177147z`: buyer `2937417490 + 208971104256z`. -/
def route11r2490 : Chain :=
  ⟨⟨2937417490, 208971104256⟩, 17,
    [⟨⟨2173410676, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨773640820, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r2490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2937417490 208971104256 :=
  path (face J) hinv route11r2490 (by decide +kernel)

/-- Row (2,11), `t = 2575 + 177147z`: buyer `3037687570 + 208971104256z`. -/
def route11r2575 : Chain :=
  ⟨⟨3037687570, 208971104256⟩, 17,
    [⟨⟨2563048882, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨2247601051, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨177788692, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨280950130, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2133465067, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r2575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3037687570 208971104256 :=
  path (face J) hinv route11r2575 (by decide +kernel)

/-- Row (2,11), `t = 2749 + 177147z`: buyer `3242946322 + 208971104256z`. -/
def route11r2749 : Chain :=
  ⟨⟨3242946322, 208971104256⟩, 17,
    [⟨⟨1199736532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1799604820, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r2749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3242946322 208971104256 :=
  path (face J) hinv route11r2749 (by decide +kernel)

/-- Row (2,11), `t = 2782 + 177147z`: buyer `3281874706 + 208971104256z`. -/
def route11r2782 : Chain :=
  ⟨⟨3281874706, 208971104256⟩, 17,
    [⟨⟨2428276411, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨341476210, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2048858290, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨607069099, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1728724123, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r2782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3281874706 208971104256 :=
  path (face J) hinv route11r2782 (by decide +kernel)

/-- Row (2,11), `t = 3120 + 177147z`: buyer `3680595730 + 208971104256z`. -/
def route11r3120 : Chain :=
  ⟨⟨3680595730, 208971104256⟩, 17,
    [⟨⟨1938749995, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨23935186, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨71805556, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1361646091, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2908125019, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r3120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3680595730 208971104256 :=
  path (face J) hinv route11r3120 (by decide +kernel)

/-- Row (2,11), `t = 3193 + 177147z`: buyer `3766710034 + 208971104256z`. -/
def route11r3193 : Chain :=
  ⟨⟨3766710034, 208971104256⟩, 17,
    [⟨⟨3178161586, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨2351538523, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨696752155, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨65320498, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2787008626, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r3193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3766710034 208971104256 :=
  path (face J) hinv route11r3193 (by decide +kernel)

/-- Row (2,11), `t = 3259 + 177147z`: buyer `3844566802 + 208971104256z`. -/
def route11r3259 : Chain :=
  ⟨⟨3844566802, 208971104256⟩, 17,
    [⟨⟨2278261810, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨2844615259, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r3259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3844566802 208971104256 :=
  path (face J) hinv route11r3259 (by decide +kernel)

/-- Row (2,11), `t = 3282 + 177147z`: buyer `3871698706 + 208971104256z`. -/
def route11r3282 : Chain :=
  ⟨⟨3871698706, 208971104256⟩, 17,
    [⟨⟨2417082418, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨604270612, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨254926612, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨2864690290, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨3059119963, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r3282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3871698706 208971104256 :=
  path (face J) hinv route11r3282 (by decide +kernel)

/-- Row (2,11), `t = 3466 + 177147z`: buyer `4088753938 + 208971104256z`. -/
def route11r3466 : Chain :=
  ⟨⟨4088753938, 208971104256⟩, 17,
    [⟨⟨3449886130, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨1435831282, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨756322651, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3025290610, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r3466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4088753938 208971104256 :=
  path (face J) hinv route11r3466 (by decide +kernel)

/-- Row (2,11), `t = 3489 + 177147z`: buyer `4115885842 + 208971104256z`. -/
def route11r3489 : Chain :=
  ⟨⟨4115885842, 208971104256⟩, 17,
    [⟨⟨2168038603, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨481786354, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3045365650, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r3489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4115885842 208971104256 :=
  path (face J) hinv route11r3489 (by decide +kernel)

/-- Row (2,11), `t = 3528 + 177147z`: buyer `4161892114 + 208971104256z`. -/
def route11r3528 : Chain :=
  ⟨⟨4161892114, 208971104256⟩, 17,
    [⟨⟨3464331634, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨866082907, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨2923029874, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨192462868, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1154776852, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨2309554450, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r3528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4161892114 208971104256 :=
  path (face J) hinv route11r3528 (by decide +kernel)

/-- Row (2,11), `t = 3567 + 177147z`: buyer `4207898386 + 208971104256z`. -/
def route11r3567 : Chain :=
  ⟨⟨4207898386, 208971104256⟩, 17,
    [⟨⟨2216506123, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨197245234, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨415594891, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨875656747, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨778361554, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r3567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4207898386 208971104256 :=
  path (face J) hinv route11r3567 (by decide +kernel)

/-- Row (2,11), `t = 4011 + 177147z`: buyer `4731662098 + 208971104256z`. -/
def route11r4011 : Chain :=
  ⟨⟨4731662098, 208971104256⟩, 17,
    [⟨⟨2215465012, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨437622715, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨246162763, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1750490875, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r4011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4731662098 208971104256 :=
  path (face J) hinv route11r4011 (by decide +kernel)

/-- Row (2,11), `t = 4012 + 177147z`: buyer `4732841746 + 208971104256z`. -/
def route11r4012 : Chain :=
  ⟨⟨4732841746, 208971104256⟩, 17,
    [⟨⟨875463634, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨164149435, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3501854578, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r4012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4732841746 208971104256 :=
  path (face J) hinv route11r4012 (by decide +kernel)

/-- Row (2,11), `t = 4078 + 177147z`: buyer `4810698514 + 208971104256z`. -/
def route11r4078 : Chain :=
  ⟨⟨4810698514, 208971104256⟩, 17,
    [⟨⟨1126235764, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨158376907, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2669595058, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3559461211, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r4078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4810698514 208971104256 :=
  path (face J) hinv route11r4078 (by decide +kernel)

/-- Row (2,11), `t = 4285 + 177147z`: buyer `5054885650 + 208971104256z`. -/
def route11r4285 : Chain :=
  ⟨⟨5054885650, 208971104256⟩, 17,
    [⟨⟨2995487794, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨591701140, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨748871956, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨3740136562, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r4285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5054885650 208971104256 :=
  path (face J) hinv route11r4285 (by decide +kernel)

/-- Row (2,11), `t = 4315 + 177147z`: buyer `5090275090 + 208971104256z`. -/
def route11r4315 : Chain :=
  ⟨⟨5090275090, 208971104256⟩, 17,
    [⟨⟨1005486427, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1340648596, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨297921970, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨3766321396, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r4315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5090275090 208971104256 :=
  path (face J) hinv route11r4315 (by decide +kernel)

/-- Row (2,11), `t = 4469 + 177147z`: buyer `5271940882 + 208971104256z`. -/
def route11r4469 : Chain :=
  ⟨⟨5271940882, 208971104256⟩, 17,
    [⟨⟨439328404, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨4388329108, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨975184219, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1851326290, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r4469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5271940882 208971104256 :=
  path (face J) hinv route11r4469 (by decide +kernel)

/-- Row (2,11), `t = 4557 + 177147z`: buyer `5375749906 + 208971104256z`. -/
def route11r4557 : Chain :=
  ⟨⟨5375749906, 208971104256⟩, 17,
    [⟨⟨1887780475, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1988772859, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r4557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5375749906 208971104256 :=
  path (face J) hinv route11r4557 (by decide +kernel)

/-- Row (2,11), `t = 4824 + 177147z`: buyer `5690715922 + 208971104256z`. -/
def route11r4824 : Chain :=
  ⟨⟨5690715922, 208971104256⟩, 17,
    [⟨⟨2105295346, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨526323835, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2664514450, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r4824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5690715922 208971104256 :=
  path (face J) hinv route11r4824 (by decide +kernel)

/-- Row (2,11), `t = 4830 + 177147z`: buyer `5697793810 + 208971104256z`. -/
def route11r4830 : Chain :=
  ⟨⟨5697793810, 208971104256⟩, 17,
    [⟨⟨526978459, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1778552308, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2107913851, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r4830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5697793810 208971104256 :=
  path (face J) hinv route11r4830 (by decide +kernel)

/-- Row (2,11), `t = 4831 + 177147z`: buyer `5698973458 + 208971104256z`. -/
def route11r4831 : Chain :=
  ⟨⟨5698973458, 208971104256⟩, 17,
    [⟨⟨1054175122, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3557841067, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨375241051, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4216700530, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r4831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5698973458 208971104256 :=
  path (face J) hinv route11r4831 (by decide +kernel)

/-- Row (2,11), `t = 4902 + 177147z`: buyer `5782728466 + 208971104256z`. -/
def route11r4902 : Chain :=
  ⟨⟨5782728466, 208971104256⟩, 17,
    [⟨⟨2707596658, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨507674386, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨2139335668, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨802250866, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨4569069403, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r4902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5782728466 208971104256 :=
  path (face J) hinv route11r4902 (by decide +kernel)

/-- Row (2,11), `t = 4920 + 177147z`: buyer `5803962130 + 208971104256z`. -/
def route11r4920 : Chain :=
  ⟨⟨5803962130, 208971104256⟩, 17,
    [⟨⟨4897093042, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨1073595547, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2717538706, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1528615540, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r4920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5803962130 208971104256 :=
  path (face J) hinv route11r4920 (by decide +kernel)

/-- Row (2,11), `t = 4944 + 177147z`: buyer `5832273682 + 208971104256z`. -/
def route11r4944 : Chain :=
  ⟨⟨5832273682, 208971104256⟩, 17,
    [⟨⟨4315330036, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨910264852, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2048096107, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r4944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5832273682 208971104256 :=
  path (face J) hinv route11r4944 (by decide +kernel)

/-- Row (2,11), `t = 5170 + 177147z`: buyer `6098874130 + 208971104256z`. -/
def route11r5170 : Chain :=
  ⟨⟨6098874130, 208971104256⟩, 17,
    [⟨⟨1070858548, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨846110251, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4512589147, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r5170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6098874130 208971104256 :=
  path (face J) hinv route11r5170 (by decide +kernel)

/-- Row (2,11), `t = 5384 + 177147z`: buyer `6351318802 + 208971104256z`. -/
def route11r5384 : Chain :=
  ⟨⟨6351318802, 208971104256⟩, 17,
    [⟨⟨2822808340, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨185863924, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4699374292, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r5384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6351318802 208971104256 :=
  path (face J) hinv route11r5384 (by decide +kernel)

/-- Row (2,11), `t = 5517 + 177147z`: buyer `6508211986 + 208971104256z`. -/
def route11r5517 : Chain :=
  ⟨⟨6508211986, 208971104256⟩, 17,
    [⟨⟨1928359090, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨3611595250, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2407730194, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r5517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6508211986 208971104256 :=
  path (face J) hinv route11r5517 (by decide +kernel)

/-- Row (2,11), `t = 5631 + 177147z`: buyer `6642691858 + 208971104256z`. -/
def route11r5631 : Chain :=
  ⟨⟨6642691858, 208971104256⟩, 17,
    [⟨⟨1555124923, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨123012811, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨2764666603, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨4914962740, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5248546651, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r5631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6642691858 208971104256 :=
  path (face J) hinv route11r5631 (by decide +kernel)

/-- Row (2,11), `t = 5657 + 177147z`: buyer `6673362706 + 208971104256z`. -/
def route11r5657 : Chain :=
  ⟨⟨6673362706, 208971104256⟩, 17,
    [⟨⟨556113556, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨292932244, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4937656276, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r5657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6673362706 208971104256 :=
  path (face J) hinv route11r5657 (by decide +kernel)

/-- Row (2,11), `t = 5659 + 177147z`: buyer `6675722002 + 208971104256z`. -/
def route11r5659 : Chain :=
  ⟨⟨6675722002, 208971104256⟩, 17,
    [⟨⟨5274644500, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨390714418, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1234850482, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r5659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6675722002 208971104256 :=
  path (face J) hinv route11r5659 (by decide +kernel)

/-- Row (2,11), `t = 5758 + 177147z`: buyer `6792507154 + 208971104256z`. -/
def route11r5758 : Chain :=
  ⟨⟨6792507154, 208971104256⟩, 17,
    [⟨⟨5731177906, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨2827019179, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨39264148, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨235584946, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2512905940, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r5758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6792507154 208971104256 :=
  path (face J) hinv route11r5758 (by decide +kernel)

/-- Row (2,11), `t = 5868 + 177147z`: buyer `6922268434 + 208971104256z`. -/
def route11r5868 : Chain :=
  ⟨⟨6922268434, 208971104256⟩, 17,
    [⟨⟨5121822907, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1920683602, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r5868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6922268434 208971104256 :=
  path (face J) hinv route11r5868 (by decide +kernel)

/-- Row (2,11), `t = 5902 + 177147z`: buyer `6962376466 + 208971104256z`. -/
def route11r5902 : Chain :=
  ⟨⟨6962376466, 208971104256⟩, 17,
    [⟨⟨5874505138, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨321968692, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2575750987, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5795436466, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r5902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6962376466 208971104256 :=
  path (face J) hinv route11r5902 (by decide +kernel)

/-- Row (2,11), `t = 6141 + 177147z`: buyer `7244312338 + 208971104256z`. -/
def route11r6141 : Chain :=
  ⟨⟨7244312338, 208971104256⟩, 17,
    [⟨⟨5360104891, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨502509835, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6030118036, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r6141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7244312338 208971104256 :=
  path (face J) hinv route11r6141 (by decide +kernel)

/-- Row (2,11), `t = 6288 + 177147z`: buyer `7417720594 + 208971104256z`. -/
def route11r6288 : Chain :=
  ⟨⟨7417720594, 208971104256⟩, 17,
    [⟨⟨343025659, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4630846411, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1372102651, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r6288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7417720594 208971104256 :=
  path (face J) hinv route11r6288 (by decide +kernel)

/-- Row (2,11), `t = 6563 + 177147z`: buyer `7742123794 + 208971104256z`. -/
def route11r6563 : Chain :=
  ⟨⟨7742123794, 208971104256⟩, 17,
    [⟨⟨3440943892, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨679692619, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨1633104244, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨3058616818, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2864219122, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r6563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7742123794 208971104256 :=
  path (face J) hinv route11r6563 (by decide +kernel)

/-- Row (2,11), `t = 6871 + 177147z`: buyer `8105455378 + 208971104256z`. -/
def route11r6871 : Chain :=
  ⟨⟨8105455378, 208971104256⟩, 17,
    [⟨⟨6838977970, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨2401616404, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨88948756, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1499317300, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r6871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8105455378 208971104256 :=
  path (face J) hinv route11r6871 (by decide +kernel)

/-- Row (2,11), `t = 6910 + 177147z`: buyer `8151461650 + 208971104256z`. -/
def route11r6910 : Chain :=
  ⟨⟨8151461650, 208971104256⟩, 17,
    [⟨⟨2146887019, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6031309483, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r6910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8151461650 208971104256 :=
  path (face J) hinv route11r6910 (by decide +kernel)

/-- Row (2,11), `t = 6939 + 177147z`: buyer `8185671442 + 208971104256z`. -/
def route11r6939 : Chain :=
  ⟨⟨8185671442, 208971104256⟩, 17,
    [⟨⟨6906660274, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨3028310740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3406849588, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r6939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8185671442 208971104256 :=
  path (face J) hinv route11r6939 (by decide +kernel)

/-- Row (2,11), `t = 6945 + 177147z`: buyer `8192749330 + 208971104256z`. -/
def route11r6945 : Chain :=
  ⟨⟨8192749330, 208971104256⟩, 17,
    [⟨⟨959004946, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨852448843, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3030929227, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r6945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8192749330 208971104256 :=
  path (face J) hinv route11r6945 (by decide +kernel)

/-- Row (2,11), `t = 6976 + 177147z`: buyer `8229318418 + 208971104256z`. -/
def route11r6976 : Chain :=
  ⟨⟨8229318418, 208971104256⟩, 17,
    [⟨⟨1625544379, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨642190258, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨6088916116, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r6976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8229318418 208971104256 :=
  path (face J) hinv route11r6976 (by decide +kernel)

/-- Row (2,11), `t = 7011 + 177147z`: buyer `8270606098 + 208971104256z`. -/
def route11r7011 : Chain :=
  ⟨⟨8270606098, 208971104256⟩, 17,
    [⟨⟨764933131, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1147399723, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3872474002, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r7011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8270606098 208971104256 :=
  path (face J) hinv route11r7011 (by decide +kernel)

/-- Row (2,11), `t = 7058 + 177147z`: buyer `8326049554 + 208971104256z`. -/
def route11r7058 : Chain :=
  ⟨⟨8326049554, 208971104256⟩, 17,
    [⟨⟨693837460, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨3080244052, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨730956340, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨6160487995, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r7058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8326049554 208971104256 :=
  path (face J) hinv route11r7058 (by decide +kernel)

/-- Row (2,11), `t = 7144 + 177147z`: buyer `8427499282 + 208971104256z`. -/
def route11r7144 : Chain :=
  ⟨⟨8427499282, 208971104256⟩, 17,
    [⟨⟨6658764859, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨1479725524, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨584582923, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1558887796, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r7144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8427499282 208971104256 :=
  path (face J) hinv route11r7144 (by decide +kernel)

/-- Row (2,11), `t = 7242 + 177147z`: buyer `8543104786 + 208971104256z`. -/
def route11r7242 : Chain :=
  ⟨⟨8543104786, 208971104256⟩, 17,
    [⟨⟨5333418226, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1201374100, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨4740816187, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨6321088306, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r7242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8543104786 208971104256 :=
  path (face J) hinv route11r7242 (by decide +kernel)

/-- Row (2,11), `t = 7297 + 177147z`: buyer `8607985426 + 208971104256z`. -/
def route11r7297 : Chain :=
  ⟨⟨8607985426, 208971104256⟩, 17,
    [⟨⟨7262987698, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨2686961458, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨671740363, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1592273458, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r7297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8607985426 208971104256 :=
  path (face J) hinv route11r7297 (by decide +kernel)

/-- Row (2,11), `t = 7350 + 177147z`: buyer `8670506770 + 208971104256z`. -/
def route11r7350 : Chain :=
  ⟨⟨8670506770, 208971104256⟩, 17,
    [⟨⟨3207676852, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3044787058, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨2283590260, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r7350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8670506770 208971104256 :=
  path (face J) hinv route11r7350 (by decide +kernel)

/-- Row (2,11), `t = 7385 + 177147z`: buyer `8711794450 + 208971104256z`. -/
def route11r7385 : Chain :=
  ⟨⟨8711794450, 208971104256⟩, 17,
    [⟨⟨725982868, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨4834426996, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3222951355, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨805737835, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3059285842, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r7385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8711794450 208971104256 :=
  path (face J) hinv route11r7385 (by decide +kernel)

/-- Row (2,11), `t = 7396 + 177147z`: buyer `8724770578 + 208971104256z`. -/
def route11r7396 : Chain :=
  ⟨⟨8724770578, 208971104256⟩, 17,
    [⟨⟨2297881963, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2420813746, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3227751892, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r7396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8724770578 208971104256 :=
  path (face J) hinv route11r7396 (by decide +kernel)

/-- Row (2,11), `t = 7417 + 177147z`: buyer `8749543186 + 208971104256z`. -/
def route11r7417 : Chain :=
  ⟨⟨8749543186, 208971104256⟩, 17,
    [⟨⟨7283062315, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨128022580, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1618458292, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r7417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8749543186 208971104256 :=
  path (face J) hinv route11r7417 (by decide +kernel)

/-- Row (2,11), `t = 7491 + 177147z`: buyer `8836837138 + 208971104256z`. -/
def route11r7491 : Chain :=
  ⟨⟨8836837138, 208971104256⟩, 17,
    [⟨⟨7456081330, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨4137595435, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1634605588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3269211211, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r7491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8836837138 208971104256 :=
  path (face J) hinv route11r7491 (by decide +kernel)

/-- Row (2,11), `t = 7515 + 177147z`: buyer `8865148690 + 208971104256z`. -/
def route11r7515 : Chain :=
  ⟨⟨8865148690, 208971104256⟩, 17,
    [⟨⟨2626710706, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨194571163, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨6559370290, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r7515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8865148690 208971104256 :=
  path (face J) hinv route11r7515 (by decide +kernel)

/-- Row (2,11), `t = 7522 + 177147z`: buyer `8873406226 + 208971104256z`. -/
def route11r7522 : Chain :=
  ⟨⟨8873406226, 208971104256⟩, 17,
    [⟨⟨5539623787, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨2462055058, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨6565480084, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r7522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8873406226 208971104256 :=
  path (face J) hinv route11r7522 (by decide +kernel)

/-- Row (2,11), `t = 7605 + 177147z`: buyer `8971317010 + 208971104256z`. -/
def route11r7605 : Chain :=
  ⟨⟨8971317010, 208971104256⟩, 17,
    [⟨⟨6637924747, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5600749042, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r7605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8971317010 208971104256 :=
  path (face J) hinv route11r7605 (by decide +kernel)

/-- Row (2,11), `t = 7795 + 177147z`: buyer `9195450130 + 208971104256z`. -/
def route11r7795 : Chain :=
  ⟨⟨9195450130, 208971104256⟩, 17,
    [⟨⟨637852690, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6803762068, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r7795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9195450130 208971104256 :=
  path (face J) hinv route11r7795 (by decide +kernel)

/-- Row (2,11), `t = 7854 + 177147z`: buyer `9265049362 + 208971104256z`. -/
def route11r7854 : Chain :=
  ⟨⟨9265049362, 208971104256⟩, 17,
    [⟨⟨4880355220, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1626785074, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨6855258907, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r7854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9265049362 208971104256 :=
  path (face J) hinv route11r7854 (by decide +kernel)

/-- Row (2,11), `t = 8068 + 177147z`: buyer `9517494034 + 208971104256z`. -/
def route11r8068 : Chain :=
  ⟨⟨9517494034, 208971104256⟩, 17,
    [⟨⟨5941724635, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨3521021995, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2970862804, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨7042044052, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r8068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9517494034 208971104256 :=
  path (face J) hinv route11r8068 (by decide +kernel)

/-- Row (2,11), `t = 8116 + 177147z`: buyer `9574117138 + 208971104256z`. -/
def route11r8116 : Chain :=
  ⟨⟨9574117138, 208971104256⟩, 17,
    [⟨⟨8078161330, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨5977074187, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1328238523, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1770984946, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r8116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9574117138 208971104256 :=
  path (face J) hinv route11r8116 (by decide +kernel)

/-- Row (2,11), `t = 8341 + 177147z`: buyer `9839537938 + 208971104256z`. -/
def route11r8341 : Chain :=
  ⟨⟨9839537938, 208971104256⟩, 17,
    [⟨⟨8302110130, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨1295741620, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨383923531, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨7280326036, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r8341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9839537938 208971104256 :=
  path (face J) hinv route11r8341 (by decide +kernel)

/-- Row (2,11), `t = 8371 + 177147z`: buyer `9874927378 + 208971104256z`. -/
def route11r8371 : Chain :=
  ⟨⟨9874927378, 208971104256⟩, 17,
    [⟨⟨1826627707, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨650200978, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨2925904402, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨5201607835, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r8371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9874927378 208971104256 :=
  path (face J) hinv route11r8371 (by decide +kernel)

/-- Row (2,11), `t = 8701 + 177147z`: buyer `10264211218 + 208971104256z`. -/
def route11r8701 : Chain :=
  ⟨⟨10264211218, 208971104256⟩, 17,
    [⟨⟨5695907995, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨711988498, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3797272018, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r8701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10264211218 208971104256 :=
  path (face J) hinv route11r8701 (by decide +kernel)

/-- Row (2,11), `t = 8893 + 177147z`: buyer `10490703634 + 208971104256z`. -/
def route11r8893 : Chain :=
  ⟨⟨10490703634, 208971104256⟩, 17,
    [⟨⟨6549294610, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨3881063476, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨97136146, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨5821595227, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r8893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10490703634 208971104256 :=
  path (face J) hinv route11r8893 (by decide +kernel)

/-- Row (2,11), `t = 8926 + 177147z`: buyer `10529632018 + 208971104256z`. -/
def route11r8926 : Chain :=
  ⟨⟨10529632018, 208971104256⟩, 17,
    [⟨⟨8884377010, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨4930198066, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1947732571, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r8926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10529632018 208971104256 :=
  path (face J) hinv route11r8926 (by decide +kernel)

/-- Row (2,11), `t = 9052 + 177147z`: buyer `10678267666 + 208971104256z`. -/
def route11r9052 : Chain :=
  ⟨⟨10678267666, 208971104256⟩, 17,
    [⟨⟨7900906555, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1666597483, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r9052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10678267666 208971104256 :=
  path (face J) hinv route11r9052 (by decide +kernel)

/-- Row (2,11), `t = 9106 + 177147z`: buyer `10741968658 + 208971104256z`. -/
def route11r9106 : Chain :=
  ⟨⟨10741968658, 208971104256⟩, 17,
    [⟨⟨2829160459, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3353079115, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2514809332, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨3974019643, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r9106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10741968658 208971104256 :=
  path (face J) hinv route11r9106 (by decide +kernel)

/-- Row (2,11), `t = 9130 + 177147z`: buyer `10770280210 + 208971104256z`. -/
def route11r9130 : Chain :=
  ⟨⟨10770280210, 208971104256⟩, 17,
    [⟨⟨1418308498, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨7968987154, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r9130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10770280210 208971104256 :=
  path (face J) hinv route11r9130 (by decide +kernel)

/-- Row (2,11), `t = 9183 + 177147z`: buyer `10832801554 + 208971104256z`. -/
def route11r9183 : Chain :=
  ⟨⟨10832801554, 208971104256⟩, 17,
    [⟨⟨4508576434, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨281786059, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨8015247028, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r9183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10832801554 208971104256 :=
  path (face J) hinv route11r9183 (by decide +kernel)

/-- Row (2,11), `t = 9195 + 177147z`: buyer `10846957330 + 208971104256z`. -/
def route11r9195 : Chain :=
  ⟨⟨10846957330, 208971104256⟩, 17,
    [⟨⟨9152120242, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨1904541202, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4012860475, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8570435419, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r9195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10846957330 208971104256 :=
  path (face J) hinv route11r9195 (by decide +kernel)

/-- Row (2,11), `t = 9208 + 177147z`: buyer `10862292754 + 208971104256z`. -/
def route11r9208 : Chain :=
  ⟨⟨10862292754, 208971104256⟩, 17,
    [⟨⟨2542978450, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1430425387, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨2009266930, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r9208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10862292754 208971104256 :=
  path (face J) hinv route11r9208 (by decide +kernel)

/-- Row (2,11), `t = 9247 + 177147z`: buyer `10908299026 + 208971104256z`. -/
def route11r9247 : Chain :=
  ⟨⟨10908299026, 208971104256⟩, 17,
    [⟨⟨3232088587, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨511326514, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨8071107796, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨4035554002, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r9247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10908299026 208971104256 :=
  path (face J) hinv route11r9247 (by decide +kernel)

/-- Row (2,11), `t = 9385 + 177147z`: buyer `11071090450 + 208971104256z`. -/
def route11r9385 : Chain :=
  ⟨⟨11071090450, 208971104256⟩, 17,
    [⟨⟨3455813620, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1943894962, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨511972372, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1023944779, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11071090450 208971104256 :=
  path (face J) hinv route11r9385 (by decide +kernel)

/-- Row (2,11), `t = 9600 + 177147z`: buyer `11324714770 + 208971104256z`. -/
def route11r9600 : Chain :=
  ⟨⟨11324714770, 208971104256⟩, 17,
    [⟨⟨4189608091, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2356654555, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8947922779, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r9600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11324714770 208971104256 :=
  path (face J) hinv route11r9600 (by decide +kernel)

/-- Row (2,11), `t = 9690 + 177147z`: buyer `11430883090 + 208971104256z`. -/
def route11r9690 : Chain :=
  ⟨⟨11430883090, 208971104256⟩, 17,
    [⟨⟨2114442667, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5352183028, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r9690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11430883090 208971104256 :=
  path (face J) hinv route11r9690 (by decide +kernel)

/-- Row (2,11), `t = 9844 + 177147z`: buyer `11612548882 + 208971104256z`. -/
def route11r9844 : Chain :=
  ⟨⟨11612548882, 208971104256⟩, 17,
    [⟨⟨1359310699, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨509741515, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨8592186187, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r9844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11612548882 208971104256 :=
  path (face J) hinv route11r9844 (by decide +kernel)

/-- Row (2,11), `t = 9925 + 177147z`: buyer `11708100370 + 208971104256z`. -/
def route11r9925 : Chain :=
  ⟨⟨11708100370, 208971104256⟩, 17,
    [⟨⟨1082860651, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4331442619, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r9925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11708100370 208971104256 :=
  path (face J) hinv route11r9925 (by decide +kernel)

/-- Row (2,11), `t = 10018 + 177147z`: buyer `11817807634 + 208971104256z`. -/
def route11r10018 : Chain :=
  ⟨⟨11817807634, 208971104256⟩, 17,
    [⟨⟨6558043636, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨36474715, 644972544⟩, true, 15, 15⟩,
     ⟨⟨461112436, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2186014555, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r10018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11817807634 208971104256 :=
  path (face J) hinv route11r10018 (by decide +kernel)

/-- Row (2,11), `t = 10178 + 177147z`: buyer `12006551314 + 208971104256z`. -/
def route11r10178 : Chain :=
  ⟨⟨12006551314, 208971104256⟩, 17,
    [⟨⟨1000545940, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨4441855339, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨832847860, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2498543506, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2668122514, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r10178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12006551314 208971104256 :=
  path (face J) hinv route11r10178 (by decide +kernel)

/-- Row (2,11), `t = 10198 + 177147z`: buyer `12030144274 + 208971104256z`. -/
def route11r10198 : Chain :=
  ⟨⟨12030144274, 208971104256⟩, 17,
    [⟨⟨7128974386, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨2503453204, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1782243604, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨4450583611, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r10198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12030144274 208971104256 :=
  path (face J) hinv route11r10198 (by decide +kernel)

/-- Row (2,11), `t = 10223 + 177147z`: buyer `12059635474 + 208971104256z`. -/
def route11r10223 : Chain :=
  ⟨⟨12059635474, 208971104256⟩, 17,
    [⟨⟨1004969620, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨2230747003, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10719676180, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨74442187, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨2679918994, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r10223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12059635474 208971104256 :=
  path (face J) hinv route11r10223 (by decide +kernel)

/-- Row (2,11), `t = 10229 + 177147z`: buyer `12066713362 + 208971104256z`. -/
def route11r10229 : Chain :=
  ⟨⟨12066713362, 208971104256⟩, 17,
    [⟨⟨1005559444, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨8928224884, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r10229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12066713362 208971104256 :=
  path (face J) hinv route11r10229 (by decide +kernel)

/-- Row (2,11), `t = 10353 + 177147z`: buyer `12212989714 + 208971104256z`. -/
def route11r10353 : Chain :=
  ⟨⟨12212989714, 208971104256⟩, 17,
    [⟨⟨10304710066, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨4288786507, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1129556980, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨423583858, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4518227764, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r10353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12212989714 208971104256 :=
  path (face J) hinv route11r10353 (by decide +kernel)

/-- Row (2,11), `t = 10413 + 177147z`: buyer `12283768594 + 208971104256z`. -/
def route11r10413 : Chain :=
  ⟨⟨12283768594, 208971104256⟩, 17,
    [⟨⟨2556232075, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨9088825195, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r10413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12283768594 208971104256 :=
  path (face J) hinv route11r10413 (by decide +kernel)

/-- Row (2,11), `t = 10419 + 177147z`: buyer `12290846482 + 208971104256z`. -/
def route11r10419 : Chain :=
  ⟨⟨12290846482, 208971104256⟩, 17,
    [⟨⟨4547031058, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨576133426, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨2427821524, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1918278514, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨10230819931, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r10419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12290846482 208971104256 :=
  path (face J) hinv route11r10419 (by decide +kernel)

/-- Row (2,11), `t = 10471 + 177147z`: buyer `12352188178 + 208971104256z`. -/
def route11r10471 : Chain :=
  ⟨⟨12352188178, 208971104256⟩, 17,
    [⟨⟨2439938395, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨579008818, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨642617515, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨9759756052, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨4569724603, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r10471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12352188178 208971104256 :=
  path (face J) hinv route11r10471 (by decide +kernel)

/-- Row (2,11), `t = 10663 + 177147z`: buyer `12578680594 + 208971104256z`. -/
def route11r10663 : Chain :=
  ⟨⟨12578680594, 208971104256⟩, 17,
    [⟨⟨4969355275, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2944803124, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9307032139, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r10663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12578680594 208971104256 :=
  path (face J) hinv route11r10663 (by decide +kernel)

/-- Row (2,11), `t = 10698 + 177147z`: buyer `12619968274 + 208971104256z`. -/
def route11r10698 : Chain :=
  ⟨⟨12619968274, 208971104256⟩, 17,
    [⟨⟨11817876043, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨218849554, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨4668790555, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r10698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12619968274 208971104256 :=
  path (face J) hinv route11r10698 (by decide +kernel)

/-- Row (2,11), `t = 10699 + 177147z`: buyer `12621147922 + 208971104256z`. -/
def route11r10699 : Chain :=
  ⟨⟨12621147922, 208971104256⟩, 17,
    [⟨⟨3939660244, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨9338453938, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r10699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12621147922 208971104256 :=
  path (face J) hinv route11r10699 (by decide +kernel)

/-- Row (2,11), `t = 10811 + 177147z`: buyer `12753268498 + 208971104256z`. -/
def route11r10811 : Chain :=
  ⟨⟨12753268498, 208971104256⟩, 17,
    [⟨⟨8957028043, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1889373115, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨9436210651, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r10811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12753268498 208971104256 :=
  path (face J) hinv route11r10811 (by decide +kernel)

/-- Row (2,11), `t = 10837 + 177147z`: buyer `12783939346 + 208971104256z`. -/
def route11r10837 : Chain :=
  ⟨⟨12783939346, 208971104256⟩, 17,
    [⟨⟨7094178100, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨5320633627, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨6391969714, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨2364726043, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r10837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12783939346 208971104256 :=
  path (face J) hinv route11r10837 (by decide +kernel)

/-- Row (2,11), `t = 10843 + 177147z`: buyer `12791017234 + 208971104256z`. -/
def route11r10843 : Chain :=
  ⟨⟨12791017234, 208971104256⟩, 17,
    [⟨⟨11978053579, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2366035282, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r10843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12791017234 208971104256 :=
  path (face J) hinv route11r10843 (by decide +kernel)

/-- Row (2,11), `t = 10936 + 177147z`: buyer `12900724498 + 208971104256z`. -/
def route11r10936 : Chain :=
  ⟨⟨12900724498, 208971104256⟩, 17,
    [⟨⟨2013464692, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9545314123, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r10936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12900724498 208971104256 :=
  path (face J) hinv route11r10936 (by decide +kernel)

/-- Row (2,11), `t = 11112 + 177147z`: buyer `13108342546 + 208971104256z`. -/
def route11r11112 : Chain :=
  ⟨⟨13108342546, 208971104256⟩, 17,
    [⟨⟨7274198836, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨170489035, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨7274198827, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨242747083, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨4849465906, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r11112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13108342546 208971104256 :=
  path (face J) hinv route11r11112 (by decide +kernel)

/-- Row (2,11), `t = 11172 + 177147z`: buyer `13179121426 + 208971104256z`. -/
def route11r11172 : Chain :=
  ⟨⟨13179121426, 208971104256⟩, 17,
    [⟨⟨5206566475, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨257114395, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨4875650740, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r11172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13179121426 208971104256 :=
  path (face J) hinv route11r11172 (by decide +kernel)

/-- Row (2,11), `t = 11209 + 177147z`: buyer `13222768402 + 208971104256z`. -/
def route11r11209 : Chain :=
  ⟨⟨13222768402, 208971104256⟩, 17,
    [⟨⟨12382363828, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2751637042, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9783596107, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r11209_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13222768402 208971104256 :=
  path (face J) hinv route11r11209 (by decide +kernel)

/-- Row (2,11), `t = 11287 + 177147z`: buyer `13314780946 + 208971104256z`. -/
def route11r11287 : Chain :=
  ⟨⟨13314780946, 208971104256⟩, 17,
    [⟨⟨1231459579, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨876693394, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨3945120274, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨7013547163, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r11287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13314780946 208971104256 :=
  path (face J) hinv route11r11287 (by decide +kernel)

/-- Row (2,11), `t = 11382 + 177147z`: buyer `13426847506 + 208971104256z`. -/
def route11r11382 : Chain :=
  ⟨⟨13426847506, 208971104256⟩, 17,
    [⟨⟨7072578091, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1241824411, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10608867163, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r11382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13426847506 208971104256 :=
  path (face J) hinv route11r11382 (by decide +kernel)

/-- Row (2,11), `t = 11383 + 177147z`: buyer `13428027154 + 208971104256z`. -/
def route11r11383 : Chain :=
  ⟨⟨13428027154, 208971104256⟩, 17,
    [⟨⟨7451601076, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2483867026, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2483867035, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r11383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13428027154 208971104256 :=
  path (face J) hinv route11r11383 (by decide +kernel)

/-- Row (2,11), `t = 11518 + 177147z`: buyer `13587279634 + 208971104256z`. -/
def route11r11518 : Chain :=
  ⟨⟨13587279634, 208971104256⟩, 17,
    [⟨⟨10735628347, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨2513324971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1256662450, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2827490347, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨10053299890, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r11518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13587279634 208971104256 :=
  path (face J) hinv route11r11518 (by decide +kernel)

/-- Row (2,11), `t = 11540 + 177147z`: buyer `13613231890 + 208971104256z`. -/
def route11r11540 : Chain :=
  ⟨⟨13613231890, 208971104256⟩, 17,
    [⟨⟨3187002619, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5036251051, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r11540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13613231890 208971104256 :=
  path (face J) hinv route11r11540 (by decide +kernel)

/-- Row (2,11), `t = 11571 + 177147z`: buyer `13649800978 + 208971104256z`. -/
def route11r11571 : Chain :=
  ⟨⟨13649800978, 208971104256⟩, 17,
    [⟨⟨674064244, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1262445067, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2696257684, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3787335892, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10099559764, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r11571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13649800978 208971104256 :=
  path (face J) hinv route11r11571 (by decide +kernel)

/-- Row (2,11), `t = 11584 + 177147z`: buyer `13665136402 + 208971104256z`. -/
def route11r11584 : Chain :=
  ⟨⟨13665136402, 208971104256⟩, 17,
    [⟨⟨6398308018, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨10110906523, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r11584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13665136402 208971104256 :=
  path (face J) hinv route11r11584 (by decide +kernel)

/-- Row (2,11), `t = 11681 + 177147z`: buyer `13779562258 + 208971104256z`. -/
def route11r11681 : Chain :=
  ⟨⟨13779562258, 208971104256⟩, 17,
    [⟨⟨1148296852, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨8602512859, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨10195570747, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨85059019, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨3062124946, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r11681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13779562258 208971104256 :=
  path (face J) hinv route11r11681 (by decide +kernel)

/-- Row (2,11), `t = 11695 + 177147z`: buyer `13796077330 + 208971104256z`. -/
def route11r11695 : Chain :=
  ⟨⟨13796077330, 208971104256⟩, 17,
    [⟨⟨637986898, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨85160971, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨11483764210, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r11695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13796077330 208971104256 :=
  path (face J) hinv route11r11695 (by decide +kernel)

/-- Row (2,11), `t = 11718 + 177147z`: buyer `13823209234 + 208971104256z`. -/
def route11r11718 : Chain :=
  ⟨⟨13823209234, 208971104256⟩, 17,
    [⟨⟨7281361243, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2876587156, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5113932724, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r11718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13823209234 208971104256 :=
  path (face J) hinv route11r11718 (by decide +kernel)

/-- Row (2,11), `t = 11929 + 177147z`: buyer `14072114962 + 208971104256z`. -/
def route11r11929 : Chain :=
  ⟨⟨14072114962, 208971104256⟩, 17,
    [⟨⟨2779677019, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨6588864091, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨10412032114, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨244031986, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2603008027, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r11929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14072114962 208971104256 :=
  path (face J) hinv route11r11929 (by decide +kernel)

/-- Row (2,11), `t = 11951 + 177147z`: buyer `14098067218 + 208971104256z`. -/
def route11r11951 : Chain :=
  ⟨⟨14098067218, 208971104256⟩, 17,
    [⟨⟨1174838932, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨5215617163, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5867569522, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨81494011, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3132903826, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r11951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14098067218 208971104256 :=
  path (face J) hinv route11r11951 (by decide +kernel)

/-- Row (2,11), `t = 12094 + 177147z`: buyer `14266756882 + 208971104256z`. -/
def route11r12094 : Chain :=
  ⟨⟨14266756882, 208971104256⟩, 17,
    [⟨⟨7514999506, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2639012059, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨10556048692, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r12094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14266756882 208971104256 :=
  path (face J) hinv route11r12094 (by decide +kernel)

/-- Row (2,11), `t = 12153 + 177147z`: buyer `14336356114 + 208971104256z`. -/
def route11r12153 : Chain :=
  ⟨⟨14336356114, 208971104256⟩, 17,
    [⟨⟨5034440539, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨672016690, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨1415936395, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨10607545531, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r12153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14336356114 208971104256 :=
  path (face J) hinv route11r12153 (by decide +kernel)

/-- Row (2,11), `t = 12217 + 177147z`: buyer `14411853586 + 208971104256z`. -/
def route11r12217 : Chain :=
  ⟨⟨14411853586, 208971104256⟩, 17,
    [⟨⟨4270178827, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2026666900, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨10663406452, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨666462907, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3373968466, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r12217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14411853586 208971104256 :=
  path (face J) hinv route11r12217 (by decide +kernel)

/-- Row (2,11), `t = 12259 + 177147z`: buyer `14461398802 + 208971104256z`. -/
def route11r12259 : Chain :=
  ⟨⟨14461398802, 208971104256⟩, 17,
    [⟨⟨10700065243, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8025048946, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨7617526939, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r12259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14461398802 208971104256 :=
  path (face J) hinv route11r12259 (by decide +kernel)

/-- Row (2,11), `t = 12426 + 177147z`: buyer `14658400018 + 208971104256z`. -/
def route11r12426 : Chain :=
  ⟨⟨14658400018, 208971104256⟩, 17,
    [⟨⟨13726750411, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨1930324276, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨67862962, 967458816⟩, false, 14, 14⟩,
     ⟨⟨10845827515, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r12426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14658400018 208971104256 :=
  path (face J) hinv route11r12426 (by decide +kernel)

/-- Row (2,11), `t = 12512 + 177147z`: buyer `14759849746 + 208971104256z`. -/
def route11r12512 : Chain :=
  ⟨⟨14759849746, 208971104256⟩, 17,
    [⟨⟨6559933204, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5460445396, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2730222676, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r12512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14759849746 208971104256 :=
  path (face J) hinv route11r12512 (by decide +kernel)

/-- Row (2,11), `t = 12551 + 177147z`: buyer `14805856018 + 208971104256z`. -/
def route11r12551 : Chain :=
  ⟨⟨14805856018, 208971104256⟩, 17,
    [⟨⟨1233821332, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨6162148756, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨10954931122, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨10954930987, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6932417266, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r12551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14805856018 208971104256 :=
  path (face J) hinv route11r12551 (by decide +kernel)

/-- Row (2,11), `t = 12571 + 177147z`: buyer `14829448978 + 208971104256z`. -/
def route11r12571 : Chain :=
  ⟨⟨14829448978, 208971104256⟩, 17,
    [⟨⟨11717095483, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨10972387531, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4628975995, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r12571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14829448978 208971104256 :=
  path (face J) hinv route11r12571 (by decide +kernel)

/-- Row (2,11), `t = 12610 + 177147z`: buyer `14875455250 + 208971104256z`. -/
def route11r12610 : Chain :=
  ⟨⟨14875455250, 208971104256⟩, 17,
    [⟨⟨1547778907, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1958907691, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨11006427826, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r12610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14875455250 208971104256 :=
  path (face J) hinv route11r12610 (by decide +kernel)

/-- Row (2,11), `t = 12640 + 177147z`: buyer `14910844690 + 208971104256z`. -/
def route11r12640 : Chain :=
  ⟨⟨14910844690, 208971104256⟩, 17,
    [⟨⟨9308766898, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨981784018, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨290898955, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨11032612660, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r12640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14910844690 208971104256 :=
  path (face J) hinv route11r12640 (by decide +kernel)

/-- Row (2,11), `t = 12676 + 177147z`: buyer `14953312018 + 208971104256z`. -/
def route11r12676 : Chain :=
  ⟨⟨14953312018, 208971104256⟩, 17,
    [⟨⟨12616857010, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6223519378, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3500729650, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨11064034459, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r12676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14953312018 208971104256 :=
  path (face J) hinv route11r12676 (by decide +kernel)

/-- Row (2,11), `t = 12699 + 177147z`: buyer `14980443922 + 208971104256z`. -/
def route11r12699 : Chain :=
  ⟨⟨14980443922, 208971104256⟩, 17,
    [⟨⟨4438650034, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨6234811570, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11084109499, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r12699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14980443922 208971104256 :=
  path (face J) hinv route11r12699 (by decide +kernel)

/-- Row (2,11), `t = 12745 + 177147z`: buyer `15034707730 + 208971104256z`. -/
def route11r12745 : Chain :=
  ⟨⟨15034707730, 208971104256⟩, 17,
    [⟨⟨5279677867, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨123742450, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨219986578, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2781064891, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7919516827, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r12745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15034707730 208971104256 :=
  path (face J) hinv route11r12745 (by decide +kernel)

/-- Row (2,11), `t = 12813 + 177147z`: buyer `15114923794 + 208971104256z`. -/
def route11r12813 : Chain :=
  ⟨⟨15114923794, 208971104256⟩, 17,
    [⟨⟨12753216946, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨12581563339, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨5591805931, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r12813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15114923794 208971104256 :=
  path (face J) hinv route11r12813 (by decide +kernel)

/-- Row (2,11), `t = 12836 + 177147z`: buyer `15142055698 + 208971104256z`. -/
def route11r12836 : Chain :=
  ⟨⟨15142055698, 208971104256⟩, 17,
    [⟨⟨13459605067, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨5601843451, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r12836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15142055698 208971104256 :=
  path (face J) hinv route11r12836 (by decide +kernel)

/-- Row (2,11), `t = 12882 + 177147z`: buyer `15196319506 + 208971104256z`. -/
def route11r12882 : Chain :=
  ⟨⟨15196319506, 208971104256⟩, 17,
    [⟨⟨5621918491, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r12882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15196319506 208971104256 :=
  path (face J) hinv route11r12882 (by decide +kernel)

/-- Row (2,11), `t = 12904 + 177147z`: buyer `15222271762 + 208971104256z`. -/
def route11r12904 : Chain :=
  ⟨⟨15222271762, 208971104256⟩, 17,
    [⟨⟨11263039156, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1187898571, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2672771995, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨7127391988, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2375797330, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r12904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15222271762 208971104256 :=
  path (face J) hinv route11r12904 (by decide +kernel)

/-- Row (2,11), `t = 13030 + 177147z`: buyer `15370907410 + 208971104256z`. -/
def route11r13030 : Chain :=
  ⟨⟨15370907410, 208971104256⟩, 17,
    [⟨⟨14393972683, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨710813467, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r13030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15370907410 208971104256 :=
  path (face J) hinv route11r13030 (by decide +kernel)

/-- Row (2,11), `t = 13083 + 177147z`: buyer `15433428754 + 208971104256z`. -/
def route11r13083 : Chain :=
  ⟨⟨15433428754, 208971104256⟩, 17,
    [⟨⟨8129542699, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨254048212, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨5709637387, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5709637675, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨12194314075, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r13083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15433428754 208971104256 :=
  path (face J) hinv route11r13083 (by decide +kernel)

/-- Row (2,11), `t = 13222 + 177147z`: buyer `15597399826 + 208971104256z`. -/
def route11r13222 : Chain :=
  ⟨⟨15597399826, 208971104256⟩, 17,
    [⟨⟨4327724395, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨11540598427, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r13222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15597399826 208971104256 :=
  path (face J) hinv route11r13222 (by decide +kernel)

/-- Row (2,11), `t = 13405 + 177147z`: buyer `15813275410 + 208971104256z`. -/
def route11r13405 : Chain :=
  ⟨⟨15813275410, 208971104256⟩, 17,
    [⟨⟨6247219915, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨5850162676, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5850162955, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4936074994, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r13405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15813275410 208971104256 :=
  path (face J) hinv route11r13405 (by decide +kernel)

/-- Row (2,11), `t = 13428 + 177147z`: buyer `15840407314 + 208971104256z`. -/
def route11r13428 : Chain :=
  ⟨⟨15840407314, 208971104256⟩, 17,
    [⟨⟨4693454002, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨14080362004, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨1042989778, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨927102034, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨7416816274, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨137348443, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨5860200475, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r13428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15840407314 208971104256 :=
  path (face J) hinv route11r13428 (by decide +kernel)

/-- Row (2,11), `t = 13485 + 177147z`: buyer `15907647250 + 208971104256z`. -/
def route11r13485 : Chain :=
  ⟨⟨15907647250, 208971104256⟩, 17,
    [⟨⟨5885076052, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9931065940, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨883758187, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨349139035, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨8827614100, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r13485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15907647250 208971104256 :=
  path (face J) hinv route11r13485 (by decide +kernel)

/-- Row (2,11), `t = 13732 + 177147z`: buyer `16199020306 + 208971104256z`. -/
def route11r13732 : Chain :=
  ⟨⟨16199020306, 208971104256⟩, 17,
    [⟨⟨1264121074, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨11985740596, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r13732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16199020306 208971104256 :=
  path (face J) hinv route11r13732 (by decide +kernel)

/-- Row (2,11), `t = 13768 + 177147z`: buyer `16241487634 + 208971104256z`. -/
def route11r13768 : Chain :=
  ⟨⟨16241487634, 208971104256⟩, 17,
    [⟨⟨13703755186, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6759653842, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨4506435595, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨12017162395, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r13768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16241487634 208971104256 :=
  path (face J) hinv route11r13768 (by decide +kernel)

/-- Row (2,11), `t = 13870 + 177147z`: buyer `16361811730 + 208971104256z`. -/
def route11r13870 : Chain :=
  ⟨⟨16361811730, 208971104256⟩, 17,
    [⟨⟨1134955387, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨538660468, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2872855828, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨12106190827, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r13870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16361811730 208971104256 :=
  path (face J) hinv route11r13870 (by decide +kernel)

/-- Row (2,11), `t = 13974 + 177147z`: buyer `16484495122 + 208971104256z`. -/
def route11r13974 : Chain :=
  ⟨⟨16484495122, 208971104256⟩, 17,
    [⟨⟨13908792754, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨5145594571, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨6098482459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13024786267, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r13974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16484495122 208971104256 :=
  path (face J) hinv route11r13974 (by decide +kernel)

/-- Row (2,11), `t = 14055 + 177147z`: buyer `16580046610 + 208971104256z`. -/
def route11r14055 : Chain :=
  ⟨⟨16580046610, 208971104256⟩, 17,
    [⟨⟨8733522475, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨12267663931, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨409383883, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3066915988, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13100283739, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r14055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16580046610 208971104256 :=
  path (face J) hinv route11r14055 (by decide +kernel)

/-- Row (2,11), `t = 14083 + 177147z`: buyer `16613076754 + 208971104256z`. -/
def route11r14083 : Chain :=
  ⟨⟨16613076754, 208971104256⟩, 17,
    [⟨⟨10371461995, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨2592865522, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨4922393140, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨6146051572, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r14083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16613076754 208971104256 :=
  path (face J) hinv route11r14083 (by decide +kernel)

/-- Row (2,11), `t = 14478 + 177147z`: buyer `17079037714 + 208971104256z`. -/
def route11r14478 : Chain :=
  ⟨⟨17079037714, 208971104256⟩, 17,
    [⟨⟨3159217522, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨499798036, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨19767403, 241864704⟩, true, 12, 12⟩,
     ⟨⟨7996769371, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r14478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17079037714 208971104256 :=
  path (face J) hinv route11r14478 (by decide +kernel)

/-- Row (2,11), `t = 14505 + 177147z`: buyer `17110888210 + 208971104256z`. -/
def route11r14505 : Chain :=
  ⟨⟨17110888210, 208971104256⟩, 17,
    [⟨⟨8120987956, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨4506571378, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4747663675, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨12660436468, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r14505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17110888210 208971104256 :=
  path (face J) hinv route11r14505 (by decide +kernel)

/-- Row (2,11), `t = 14640 + 177147z`: buyer `17270140690 + 208971104256z`. -/
def route11r14640 : Chain :=
  ⟨⟨17270140690, 208971104256⟩, 17,
    [⟨⟨14571681202, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨12778268212, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨399320884, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7187775922, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨4548514420, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r14640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17270140690 208971104256 :=
  path (face J) hinv route11r14640 (by decide +kernel)

/-- Row (2,11), `t = 14689 + 177147z`: buyer `17327943442 + 208971104256z`. -/
def route11r14689 : Chain :=
  ⟨⟨17327943442, 208971104256⟩, 17,
    [⟨⟨14423666347, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨3422803636, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2704437451, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨16226623252, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨12821036779, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r14689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17327943442 208971104256 :=
  path (face J) hinv route11r14689 (by decide +kernel)

/-- Row (2,11), `t = 14946 + 177147z`: buyer `17631112978 + 208971104256z`. -/
def route11r14946 : Chain :=
  ⟨⟨17631112978, 208971104256⟩, 17,
    [⟨⟨8255262772, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6522676786, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11007017074, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨2751754258, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r14946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17631112978 208971104256 :=
  path (face J) hinv route11r14946 (by decide +kernel)

/-- Row (2,11), `t = 15073 + 177147z`: buyer `17780928274 + 208971104256z`. -/
def route11r15073 : Chain :=
  ⟨⟨17780928274, 208971104256⟩, 17,
    [⟨⟨9366085675, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3289050514, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13156202674, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨7400363986, 86973087744⟩, true, 30, 30⟩], 17⟩

theorem row11r15073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17780928274 208971104256 :=
  path (face J) hinv route11r15073 (by decide +kernel)

/-- Row (2,11), `t = 15150 + 177147z`: buyer `17871761170 + 208971104256z`. -/
def route11r15150 : Chain :=
  ⟨⟨17871761170, 208971104256⟩, 17,
    [⟨⟨13223410354, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3719083924, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6275954539, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r15150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17871761170 208971104256 :=
  path (face J) hinv route11r15150 (by decide +kernel)

/-- Row (2,11), `t = 15235 + 177147z`: buyer `17972031250 + 208971104256z`. -/
def route11r15235 : Chain :=
  ⟨⟨17972031250, 208971104256⟩, 17,
    [⟨⟨5609925298, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1402481323, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨842438962, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3324400084, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨175310155, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨13297600747, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r15235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17972031250 208971104256 :=
  path (face J) hinv route11r15235 (by decide +kernel)

/-- Row (2,11), `t = 15324 + 177147z`: buyer `18077019922 + 208971104256z`. -/
def route11r15324 : Chain :=
  ⟨⟨18077019922, 208971104256⟩, 17,
    [⟨⟨5642697259, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8034231124, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨3761798203, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13375282420, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r15324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18077019922 208971104256 :=
  path (face J) hinv route11r15324 (by decide +kernel)

/-- Row (2,11), `t = 15360 + 177147z`: buyer `18119487250 + 208971104256z`. -/
def route11r15360 : Chain :=
  ⟨⟨18119487250, 208971104256⟩, 17,
    [⟨⟨3181473748, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1675837972, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13406704219, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r15360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18119487250 208971104256 :=
  path (face J) hinv route11r15360 (by decide +kernel)

/-- Row (2,11), `t = 15407 + 177147z`: buyer `18174930706 + 208971104256z`. -/
def route11r15407 : Chain :=
  ⟨⟨18174930706, 208971104256⟩, 17,
    [⟨⟨13447727083, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨1260724411, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨112190923, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨4038873490, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r15407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18174930706 208971104256 :=
  path (face J) hinv route11r15407 (by decide +kernel)

/-- Row (2,11), `t = 15567 + 177147z`: buyer `18363674386 + 208971104256z`. -/
def route11r15567 : Chain :=
  ⟨⟨18363674386, 208971104256⟩, 17,
    [⟨⟨9673046587, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨159227083, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨13587379570, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r15567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18363674386 208971104256 :=
  path (face J) hinv route11r15567 (by decide +kernel)

/-- Row (2,11), `t = 15577 + 177147z`: buyer `18375470866 + 208971104256z`. -/
def route11r15577 : Chain :=
  ⟨⟨18375470866, 208971104256⟩, 17,
    [⟨⟨13596107851, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10197080884, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨17207573995, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r15577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18375470866 208971104256 :=
  path (face J) hinv route11r15577 (by decide +kernel)

/-- Row (2,11), `t = 15590 + 177147z`: buyer `18390806290 + 208971104256z`. -/
def route11r15590 : Chain :=
  ⟨⟨18390806290, 208971104256⟩, 17,
    [⟨⟨8173691668, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨2724563890, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨2724563899, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨13607454610, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r15590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18390806290 208971104256 :=
  path (face J) hinv route11r15590 (by decide +kernel)

/-- Row (2,11), `t = 15603 + 177147z`: buyer `18406141714 + 208971104256z`. -/
def route11r15603 : Chain :=
  ⟨⟨18406141714, 208971104256⟩, 17,
    [⟨⟨6809400667, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5107050514, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r15603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18406141714 208971104256 :=
  path (face J) hinv route11r15603 (by decide +kernel)

/-- Row (2,11), `t = 15609 + 177147z`: buyer `18413219602 + 208971104256z`. -/
def route11r15609 : Chain :=
  ⟨⟨18413219602, 208971104256⟩, 17,
    [⟨⟨6812019154, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5109014251, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨11495282347, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r15609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18413219602 208971104256 :=
  path (face J) hinv route11r15609 (by decide +kernel)

/-- Row (2,11), `t = 15612 + 177147z`: buyer `18416758546 + 208971104256z`. -/
def route11r15612 : Chain :=
  ⟨⟨18416758546, 208971104256⟩, 17,
    [⟨⟨6813328411, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨7275756466, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4850504308, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r15612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18416758546 208971104256 :=
  path (face J) hinv route11r15612 (by decide +kernel)

/-- Row (2,11), `t = 15688 + 177147z`: buyer `18506411794 + 208971104256z`. -/
def route11r15688 : Chain :=
  ⟨⟨18506411794, 208971104256⟩, 17,
    [⟨⟨5776730866, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨867488050, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨13692991627, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8665096267, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6498821908, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨18072667, 204073344⟩, true, 7, 7⟩,
     ⟨⟨5134871899, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r15688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18506411794 208971104256 :=
  path (face J) hinv route11r15688 (by decide +kernel)

/-- Row (2,11), `t = 15721 + 177147z`: buyer `18545340178 + 208971104256z`. -/
def route11r15721 : Chain :=
  ⟨⟨18545340178, 208971104256⟩, 17,
    [⟨⟨8801792308, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨13024985140, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨2572836571, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨15437019412, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨6860897524, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r15721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18545340178 208971104256 :=
  path (face J) hinv route11r15721 (by decide +kernel)

/-- Row (2,11), `t = 15730 + 177147z`: buyer `18555957010 + 208971104256z`. -/
def route11r15730 : Chain :=
  ⟨⟨18555957010, 208971104256⟩, 17,
    [⟨⟨6516220843, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1448048971, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨2574309547, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨858103156, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r15730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18555957010 208971104256 :=
  path (face J) hinv route11r15730 (by decide +kernel)

/-- Row (2,11), `t = 15793 + 177147z`: buyer `18630274834 + 208971104256z`. -/
def route11r15793 : Chain :=
  ⟨⟨18630274834, 208971104256⟩, 17,
    [⟨⟨969232402, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨817789771, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨5169239092, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6892319323, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r15793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18630274834 208971104256 :=
  path (face J) hinv route11r15793 (by decide +kernel)

/-- Row (2,11), `t = 15985 + 177147z`: buyer `18856767250 + 208971104256z`. -/
def route11r15985 : Chain :=
  ⟨⟨18856767250, 208971104256⟩, 17,
    [⟨⟨15910397362, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨2943046738, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨13952221579, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r15985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18856767250 208971104256 :=
  path (face J) hinv route11r15985 (by decide +kernel)

/-- Row (2,11), `t = 15994 + 177147z`: buyer `18867384082 + 208971104256z`. -/
def route11r15994 : Chain :=
  ⟨⟨18867384082, 208971104256⟩, 17,
    [⟨⟨8834111227, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨15705086635, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨6980038507, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨174698002, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨6980038516, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r15994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18867384082 208971104256 :=
  path (face J) hinv route11r15994 (by decide +kernel)

/-- Row (2,11), `t = 16054 + 177147z`: buyer `18938162962 + 208971104256z`. -/
def route11r16054 : Chain :=
  ⟨⟨18938162962, 208971104256⟩, 17,
    [⟨⟨14012446699, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r16054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18938162962 208971104256 :=
  path (face J) hinv route11r16054 (by decide +kernel)

/-- Row (2,11), `t = 16120 + 177147z`: buyer `19016019730 + 208971104256z`. -/
def route11r16120 : Chain :=
  ⟨⟨19016019730, 208971104256⟩, 17,
    [⟨⟨7035026644, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10552539988, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨14070053323, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨14070053332, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r16120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19016019730 208971104256 :=
  path (face J) hinv route11r16120 (by decide +kernel)

/-- Row (2,11), `t = 16214 + 177147z`: buyer `19126906642 + 208971104256z`. -/
def route11r16214 : Chain :=
  ⟨⟨19126906642, 208971104256⟩, 17,
    [⟨⟨3980277883, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10614074356, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3538024786, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r16214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19126906642 208971104256 :=
  path (face J) hinv route11r16214 (by decide +kernel)

/-- Row (2,11), `t = 16432 + 177147z`: buyer `19384069906 + 208971104256z`. -/
def route11r16432 : Chain :=
  ⟨⟨19384069906, 208971104256⟩, 17,
    [⟨⟨9076034539, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨908628274, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨189084052, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨3585593899, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r16432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19384069906 208971104256 :=
  path (face J) hinv route11r16432 (by decide +kernel)

/-- Row (2,11), `t = 16600 + 177147z`: buyer `19582250770 + 208971104256z`. -/
def route11r16600 : Chain :=
  ⟨⟨19582250770, 208971104256⟩, 17,
    [⟨⟨14489010667, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r16600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19582250770 208971104256 :=
  path (face J) hinv route11r16600 (by decide +kernel)

/-- Row (2,11), `t = 16662 + 177147z`: buyer `19655388946 + 208971104256z`. -/
def route11r16662 : Chain :=
  ⟨⟨19655388946, 208971104256⟩, 17,
    [⟨⟨10907344468, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨7271563051, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3635781490, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1363418002, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9203071915, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r16662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19655388946 208971104256 :=
  path (face J) hinv route11r16662 (by decide +kernel)

/-- Row (2,11), `t = 16739 + 177147z`: buyer `19746221842 + 208971104256z`. -/
def route11r16739 : Chain :=
  ⟨⟨19746221842, 208971104256⟩, 17,
    [⟨⟨14610333682, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨925604146, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨913145851, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4388049298, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r16739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19746221842 208971104256 :=
  path (face J) hinv route11r16739 (by decide +kernel)

/-- Row (2,11), `t = 16741 + 177147z`: buyer `19748581138 + 208971104256z`. -/
def route11r16741 : Chain :=
  ⟨⟨19748581138, 208971104256⟩, 17,
    [⟨⟨18493412914, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨7306039666, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1541117746, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨12328941979, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r16741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19748581138 208971104256 :=
  path (face J) hinv route11r16741 (by decide +kernel)

/-- Row (2,11), `t = 16810 + 177147z`: buyer `19829976850 + 208971104256z`. -/
def route11r16810 : Chain :=
  ⟨⟨19829976850, 208971104256⟩, 17,
    [⟨⟨16731542962, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨11004228370, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨917019019, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7336152244, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9284817691, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r16810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19829976850 208971104256 :=
  path (face J) hinv route11r16810 (by decide +kernel)

/-- Row (2,11), `t = 16822 + 177147z`: buyer `19844132626 + 208971104256z`. -/
def route11r16822 : Chain :=
  ⟨⟨19844132626, 208971104256⟩, 17,
    [⟨⟨16743486898, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨9291445723, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨7341389227, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6194297332, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨917673652, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r16822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19844132626 208971104256 :=
  path (face J) hinv route11r16822 (by decide +kernel)

/-- Row (2,11), `t = 16931 + 177147z`: buyer `19972714258 + 208971104256z`. -/
def route11r16931 : Chain :=
  ⟨⟨19972714258, 208971104256⟩, 17,
    [⟨⟨17753523787, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨19504603, 204073344⟩, false, 7, 7⟩,
     ⟨⟨6234433300, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨7388958331, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r16931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19972714258 208971104256 :=
  path (face J) hinv route11r16931 (by decide +kernel)

/-- Row (2,11), `t = 17038 + 177147z`: buyer `20098936594 + 208971104256z`. -/
def route11r17038 : Chain :=
  ⟨⟨20098936594, 208971104256⟩, 17,
    [⟨⟨14871309202, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1858913650, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4182555826, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8365111444, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r17038_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20098936594 208971104256 :=
  path (face J) hinv route11r17038 (by decide +kernel)

/-- Row (2,11), `t = 17212 + 177147z`: buyer `20304195346 + 208971104256z`. -/
def route11r17212 : Chain :=
  ⟨⟨20304195346, 208971104256⟩, 17,
    [⟨⟨17131664818, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6016057876, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨15023181268, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r17212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20304195346 208971104256 :=
  path (face J) hinv route11r17212 (by decide +kernel)

/-- Row (2,11), `t = 17454 + 177147z`: buyer `20589670162 + 208971104256z`. -/
def route11r17454 : Chain :=
  ⟨⟨20589670162, 208971104256⟩, 17,
    [⟨⟨17138706292, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨11425804210, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨7617202795, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r17454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20589670162 208971104256 :=
  path (face J) hinv route11r17454 (by decide +kernel)

/-- Row (2,11), `t = 17758 + 177147z`: buyer `20948283154 + 208971104256z`. -/
def route11r17758 : Chain :=
  ⟨⟨20948283154, 208971104256⟩, 17,
    [⟨⟨12413797426, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨3269477323, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨5517243442, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨15499745236, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r17758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20948283154 208971104256 :=
  path (face J) hinv route11r17758 (by decide +kernel)

/-- Row (2,11), `t = 17845 + 177147z`: buyer `21050912530 + 208971104256z`. -/
def route11r17845 : Chain :=
  ⟨⟨21050912530, 208971104256⟩, 17,
    [⟨⟨5544273259, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨231011371, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨7392364363, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨7787840626, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r17845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21050912530 208971104256 :=
  path (face J) hinv route11r17845 (by decide +kernel)

/-- Row (2,11), `t = 17880 + 177147z`: buyer `21092200210 + 208971104256z`. -/
def route11r17880 : Chain :=
  ⟨⟨21092200210, 208971104256⟩, 17,
    [⟨⟨2468954386, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3901557547, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2926168498, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3901557556, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r17880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21092200210 208971104256 :=
  path (face J) hinv route11r17880 (by decide +kernel)

/-- Row (2,11), `t = 17934 + 177147z`: buyer `21155901202 + 208971104256z`. -/
def route11r17934 : Chain :=
  ⟨⟨21155901202, 208971104256⟩, 17,
    [⟨⟨17850291634, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨7826681458, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4402508347, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1100627083, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6603762484, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r17934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21155901202 208971104256 :=
  path (face J) hinv route11r17934 (by decide +kernel)

/-- Row (2,11), `t = 17946 + 177147z`: buyer `21170056978 + 208971104256z`. -/
def route11r17946 : Chain :=
  ⟨⟨21170056978, 208971104256⟩, 17,
    [⟨⟨15663836827, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3717101899, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨9912271762, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r17946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21170056978 208971104256 :=
  path (face J) hinv route11r17946 (by decide +kernel)

/-- Row (2,11), `t = 18066 + 177147z`: buyer `21311614738 + 208971104256z`. -/
def route11r18066 : Chain :=
  ⟨⟨21311614738, 208971104256⟩, 17,
    [⟨⟨17981674930, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨7884288091, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11826431380, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨7483914091, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r18066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21311614738 208971104256 :=
  path (face J) hinv route11r18066 (by decide +kernel)

/-- Row (2,11), `t = 18320 + 177147z`: buyer `21611245330 + 208971104256z`. -/
def route11r18320 : Chain :=
  ⟨⟨21611245330, 208971104256⟩, 17,
    [⟨⟨1800937108, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨7995137266, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3372948532, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1998784306, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7589134162, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r18320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21611245330 208971104256 :=
  path (face J) hinv route11r18320 (by decide +kernel)

/-- Row (2,11), `t = 18376 + 177147z`: buyer `21677305618 + 208971104256z`. -/
def route11r18376 : Chain :=
  ⟨⟨21677305618, 208971104256⟩, 17,
    [⟨⟨1903083067, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2537444107, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨9022024468, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2004894100, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r18376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21677305618 208971104256 :=
  path (face J) hinv route11r18376 (by decide +kernel)

/-- Row (2,11), `t = 18389 + 177147z`: buyer `21692641042 + 208971104256z`. -/
def route11r18389 : Chain :=
  ⟨⟨21692641042, 208971104256⟩, 17,
    [⟨⟨9641173780, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨4012624891, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r18389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21692641042 208971104256 :=
  path (face J) hinv route11r18389 (by decide +kernel)

/-- Row (2,11), `t = 18426 + 177147z`: buyer `21736288018 + 208971104256z`. -/
def route11r18426 : Chain :=
  ⟨⟨21736288018, 208971104256⟩, 17,
    [⟨⟨18339993010, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨2261642932, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4020698548, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r18426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21736288018 208971104256 :=
  path (face J) hinv route11r18426 (by decide +kernel)

/-- Row (2,11), `t = 18523 + 177147z`: buyer `21850713874 + 208971104256z`. -/
def route11r18523 : Chain :=
  ⟨⟨21850713874, 208971104256⟩, 17,
    [⟨⟨17264761579, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨3836613682, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨6062796946, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1918306738, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨8083729243, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r18523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21850713874 208971104256 :=
  path (face J) hinv route11r18523 (by decide +kernel)

/-- Row (2,11), `t = 18646 + 177147z`: buyer `21995810578 + 208971104256z`. -/
def route11r18646 : Chain :=
  ⟨⟨21995810578, 208971104256⟩, 17,
    [⟨⟨17379405883, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨4577292082, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16274816299, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r18646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21995810578 208971104256 :=
  path (face J) hinv route11r18646 (by decide +kernel)

/-- Row (2,11), `t = 18834 + 177147z`: buyer `22217584402 + 208971104256z`. -/
def route11r18834 : Chain :=
  ⟨⟨22217584402, 208971104256⟩, 17,
    [⟨⟨4109726971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3467582164, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨548582347, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨2600686603, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨17554634587, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r18834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22217584402 208971104256 :=
  path (face J) hinv route11r18834 (by decide +kernel)

/-- Row (2,11), `t = 18862 + 177147z`: buyer `22250614546 + 208971104256z`. -/
def route11r18862 : Chain :=
  ⟨⟨22250614546, 208971104256⟩, 17,
    [⟨⟨18773956018, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨8231673547, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r18862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22250614546 208971104256 :=
  path (face J) hinv route11r18862 (by decide +kernel)

/-- Row (2,11), `t = 18889 + 177147z`: buyer `22282465042 + 208971104256z`. -/
def route11r18889 : Chain :=
  ⟨⟨22282465042, 208971104256⟩, 17,
    [⟨⟨17605898299, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨9273888811, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨72452251, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1467158194, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨4121728363, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r18889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22282465042 208971104256 :=
  path (face J) hinv route11r18889 (by decide +kernel)

/-- Row (2,11), `t = 19014 + 177147z`: buyer `22429921042 + 208971104256z`. -/
def route11r19014 : Chain :=
  ⟨⟨22429921042, 208971104256⟩, 17,
    [⟨⟨8298008443, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5907468916, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r19014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22429921042 208971104256 :=
  path (face J) hinv route11r19014 (by decide +kernel)

/-- Row (2,11), `t = 19077 + 177147z`: buyer `22504238866 + 208971104256z`. -/
def route11r19077 : Chain :=
  ⟨⟨22504238866, 208971104256⟩, 17,
    [⟨⟨12488253787, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨8325500338, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16651005076, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r19077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22504238866 208971104256 :=
  path (face J) hinv route11r19077 (by decide +kernel)

/-- Row (2,11), `t = 19343 + 177147z`: buyer `22818025234 + 208971104256z`. -/
def route11r19343 : Chain :=
  ⟨⟨22818025234, 208971104256⟩, 17,
    [⟨⟨14245180786, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨6331191508, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4006457812, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨16883177266, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r19343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22818025234 208971104256 :=
  path (face J) hinv route11r19343 (by decide +kernel)

/-- Row (2,11), `t = 19373 + 177147z`: buyer `22853414674 + 208971104256z`. -/
def route11r19373 : Chain :=
  ⟨⟨22853414674, 208971104256⟩, 17,
    [⟨⟨1904451220, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨10700455636, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨9511516180, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16909362100, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r19373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22853414674 208971104256 :=
  path (face J) hinv route11r19373 (by decide +kernel)

/-- Row (2,11), `t = 19380 + 177147z`: buyer `22861672210 + 208971104256z`. -/
def route11r19380 : Chain :=
  ⟨⟨22861672210, 208971104256⟩, 17,
    [⟨⟨4228867963, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4228867954, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨21408644116, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r19380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22861672210 208971104256 :=
  path (face J) hinv route11r19380 (by decide +kernel)

/-- Row (2,11), `t = 19616 + 177147z`: buyer `23140069138 + 208971104256z`. -/
def route11r19616 : Chain :=
  ⟨⟨23140069138, 208971104256⟩, 17,
    [⟨⟨1928339092, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨3047251924, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨17121459250, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r19616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23140069138 208971104256 :=
  path (face J) hinv route11r19616 (by decide +kernel)

/-- Row (2,11), `t = 19638 + 177147z`: buyer `23166021394 + 208971104256z`. -/
def route11r19638 : Chain :=
  ⟨⟨23166021394, 208971104256⟩, 17,
    [⟨⟨16270237243, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨7231216555, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8570330731, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r19638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23166021394 208971104256 :=
  path (face J) hinv route11r19638 (by decide +kernel)

/-- Row (2,11), `t = 19770 + 177147z`: buyer `23321734930 + 208971104256z`. -/
def route11r19770 : Chain :=
  ⟨⟨23321734930, 208971104256⟩, 17,
    [⟨⟨6470953012, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨19412862292, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨8627937364, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r19770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23321734930 208971104256 :=
  path (face J) hinv route11r19770 (by decide +kernel)

/-- Row (2,11), `t = 19896 + 177147z`: buyer `23470370578 + 208971104256z`. -/
def route11r19896 : Chain :=
  ⟨⟨23470370578, 208971104256⟩, 17,
    [⟨⟨7326218386, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨915777298, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨203506066, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨17365851028, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r19896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23470370578 208971104256 :=
  path (face J) hinv route11r19896 (by decide +kernel)

/-- Row (2,11), `t = 19909 + 177147z`: buyer `23485706002 + 208971104256z`. -/
def route11r19909 : Chain :=
  ⟨⟨23485706002, 208971104256⟩, 17,
    [⟨⟨19816064434, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨3092767867, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2172149524, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3258224587, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨17377197787, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r19909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23485706002 208971104256 :=
  path (face J) hinv route11r19909 (by decide +kernel)

/-- Row (2,11), `t = 19981 + 177147z`: buyer `23570640658 + 208971104256z`. -/
def route11r19981 : Chain :=
  ⟨⟨23570640658, 208971104256⟩, 17,
    [⟨⟨18623716075, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨4138603570, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨72748891, 644972544⟩, true, 15, 15⟩,
     ⟨⟨4360010347, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r19981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23570640658 208971104256 :=
  path (face J) hinv route11r19981 (by decide +kernel)

/-- Row (2,11), `t = 20014 + 177147z`: buyer `23609569042 + 208971104256z`. -/
def route11r20014 : Chain :=
  ⟨⟨23609569042, 208971104256⟩, 17,
    [⟨⟨16581754900, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨3275408404, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1091803348, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2183605588, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r20014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23609569042 208971104256 :=
  path (face J) hinv route11r20014 (by decide +kernel)

/-- Row (2,11), `t = 20218 + 177147z`: buyer `23850217234 + 208971104256z`. -/
def route11r20218 : Chain :=
  ⟨⟨23850217234, 208971104256⟩, 17,
    [⟨⟨8823450772, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1240797844, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨13235176180, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r20218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23850217234 208971104256 :=
  path (face J) hinv route11r20218 (by decide +kernel)

/-- Row (2,11), `t = 20278 + 177147z`: buyer `23920996114 + 208971104256z`. -/
def route11r20278 : Chain :=
  ⟨⟨23920996114, 208971104256⟩, 17,
    [⟨⟨17699271211, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2488960018, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r20278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23920996114 208971104256 :=
  path (face J) hinv route11r20278 (by decide +kernel)

/-- Row (2,11), `t = 20472 + 177147z`: buyer `24149847826 + 208971104256z`. -/
def route11r20472 : Chain :=
  ⟨⟨24149847826, 208971104256⟩, 17,
    [⟨⟨4467149947, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2120151259, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6360453748, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r20472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24149847826 208971104256 :=
  path (face J) hinv route11r20472 (by decide +kernel)

/-- Row (2,11), `t = 20610 + 177147z`: buyer `24312639250 + 208971104256z`. -/
def route11r20610 : Chain :=
  ⟨⟨24312639250, 208971104256⟩, 17,
    [⟨⟨7203744946, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨10118840635, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨843236722, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4497262516, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r20610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24312639250 208971104256 :=
  path (face J) hinv route11r20610 (by decide +kernel)

/-- Row (2,11), `t = 20627 + 177147z`: buyer `24332693266 + 208971104256z`. -/
def route11r20627 : Chain :=
  ⟨⟨24332693266, 208971104256⟩, 17,
    [⟨⟨2027724436, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨18003888244, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨13502915506, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨5407265170, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r20627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24332693266 208971104256 :=
  path (face J) hinv route11r20627 (by decide +kernel)

/-- Row (2,11), `t = 20662 + 177147z`: buyer `24373980946 + 208971104256z`. -/
def route11r20662 : Chain :=
  ⟨⟨24373980946, 208971104256⟩, 17,
    [⟨⟨12838969387, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨4508609275, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r20662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24373980946 208971104256 :=
  path (face J) hinv route11r20662 (by decide +kernel)

/-- Row (2,11), `t = 20692 + 177147z`: buyer `24409370386 + 208971104256z`. -/
def route11r20692 : Chain :=
  ⟨⟨24409370386, 208971104256⟩, 17,
    [⟨⟨5714493652, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3809662507, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨18060621940, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r20692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24409370386 208971104256 :=
  path (face J) hinv route11r20692 (by decide +kernel)

/-- Row (2,11), `t = 20708 + 177147z`: buyer `24428244754 + 208971104256z`. -/
def route11r20708 : Chain :=
  ⟨⟨24428244754, 208971104256⟩, 17,
    [⟨⟨2035687060, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨18074587195, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4518646795, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5428498834, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r20708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24428244754 208971104256 :=
  path (face J) hinv route11r20708 (by decide +kernel)

/-- Row (2,11), `t = 20727 + 177147z`: buyer `24450658066 + 208971104256z`. -/
def route11r20727 : Chain :=
  ⟨⟨24450658066, 208971104256⟩, 17,
    [⟨⟨20630242738, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨9045585451, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15264425458, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r20727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24450658066 208971104256 :=
  path (face J) hinv route11r20727 (by decide +kernel)

/-- Row (2,11), `t = 20802 + 177147z`: buyer `24539131666 + 208971104256z`. -/
def route11r20802 : Chain :=
  ⟨⟨24539131666, 208971104256⟩, 17,
    [⟨⟨7659829531, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1702184338, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨7100443, 60466176⟩, false, 10, 10⟩,
     ⟨⟨10213106059, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨9078316498, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r20802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24539131666 208971104256 :=
  path (face J) hinv route11r20802 (by decide +kernel)

/-- Row (2,11), `t = 21001 + 177147z`: buyer `24773881618 + 208971104256z`. -/
def route11r21001 : Chain :=
  ⟨⟨24773881618, 208971104256⟩, 17,
    [⟨⟨4893606235, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨17399488843, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨18330325723, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r21001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24773881618 208971104256 :=
  path (face J) hinv route11r21001 (by decide +kernel)

/-- Row (2,11), `t = 21011 + 177147z`: buyer `24785678098 + 208971104256z`. -/
def route11r21011 : Chain :=
  ⟨⟨24785678098, 208971104256⟩, 17,
    [⟨⟨2065473172, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨18339054004, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r21011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24785678098 208971104256 :=
  path (face J) hinv route11r21011 (by decide +kernel)

/-- Row (2,11), `t = 21102 + 177147z`: buyer `24893026066 + 208971104256z`. -/
def route11r21102 : Chain :=
  ⟨⟨24893026066, 208971104256⟩, 17,
    [⟨⟨13112375851, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3453465268, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1151155090, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17483167828, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨19668563803, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r21102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24893026066 208971104256 :=
  path (face J) hinv route11r21102 (by decide +kernel)

/-- Row (2,11), `t = 21231 + 177147z`: buyer `25045200658 + 208971104256z`. -/
def route11r21231 : Chain :=
  ⟨⟨25045200658, 208971104256⟩, 17,
    [⟨⟨17590044907, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨12522600370, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨618400018, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨9265538107, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18531076114, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r21231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25045200658 208971104256 :=
  path (face J) hinv route11r21231 (by decide +kernel)

/-- Row (2,11), `t = 21309 + 177147z`: buyer `25137213202 + 208971104256z`. -/
def route11r21309 : Chain :=
  ⟨⟨25137213202, 208971104256⟩, 17,
    [⟨⟨17654668219, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1178306866, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6974683732, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨20924051284, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨4649789170, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r21309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25137213202 208971104256 :=
  path (face J) hinv route11r21309 (by decide +kernel)

/-- Row (2,11), `t = 21480 + 177147z`: buyer `25338933010 + 208971104256z`. -/
def route11r21480 : Chain :=
  ⟨⟨25338933010, 208971104256⟩, 17,
    [⟨⟨11864228347, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨9374205115, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r21480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25338933010 208971104256 :=
  path (face J) hinv route11r21480 (by decide +kernel)

/-- Row (2,11), `t = 21511 + 177147z`: buyer `25375502098 + 208971104256z`. -/
def route11r21511 : Chain :=
  ⟨⟨25375502098, 208971104256⟩, 17,
    [⟨⟨15037334578, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨24780763, 204073344⟩, false, 7, 7⟩,
     ⟨⟨293366674, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨18775467892, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r21511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25375502098 208971104256 :=
  path (face J) hinv route11r21511 (by decide +kernel)

/-- Row (2,11), `t = 21760 + 177147z`: buyer `25669234450 + 208971104256z`. -/
def route11r21760 : Chain :=
  ⟨⟨25669234450, 208971104256⟩, 17,
    [⟨⟨10140932107, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2253540466, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4748200498, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21366902260, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r21760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25669234450 208971104256 :=
  path (face J) hinv route11r21760 (by decide +kernel)

/-- Row (2,11), `t = 21777 + 177147z`: buyer `25689288466 + 208971104256z`. -/
def route11r21777 : Chain :=
  ⟨⟨25689288466, 208971104256⟩, 17,
    [⟨⟨1268606836, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨7127865019, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨7127865010, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨19007640082, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r21777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25689288466 208971104256 :=
  path (face J) hinv route11r21777 (by decide +kernel)

/-- Row (2,11), `t = 21925 + 177147z`: buyer `25863876370 + 208971104256z`. -/
def route11r21925 : Chain :=
  ⟨⟨25863876370, 208971104256⟩, 17,
    [⟨⟨10764460459, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1345557547, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2392102324, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r21925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25863876370 208971104256 :=
  path (face J) hinv route11r21925 (by decide +kernel)

/-- Row (2,11), `t = 22070 + 177147z`: buyer `26034925330 + 208971104256z`. -/
def route11r22070 : Chain :=
  ⟨⟨26034925330, 208971104256⟩, 17,
    [⟨⟨23142155851, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨19263378619, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r22070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26034925330 208971104256 :=
  path (face J) hinv route11r22070 (by decide +kernel)

/-- Row (2,11), `t = 22117 + 177147z`: buyer `26090368786 + 208971104256z`. -/
def route11r22117 : Chain :=
  ⟨⟨26090368786, 208971104256⟩, 17,
    [⟨⟨22013748658, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨16288088779, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1717884370, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨4826100340, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16288088788, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r22117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26090368786 208971104256 :=
  path (face J) hinv route11r22117 (by decide +kernel)

/-- Row (2,11), `t = 22155 + 177147z`: buyer `26135195410 + 208971104256z`. -/
def route11r22155 : Chain :=
  ⟨⟨26135195410, 208971104256⟩, 17,
    [⟨⟨9668784475, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨509877298, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨4588895764, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨21754765108, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨20650030939, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r22155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26135195410 208971104256 :=
  path (face J) hinv route11r22155 (by decide +kernel)

/-- Row (2,11), `t = 22299 + 177147z`: buyer `26305064722 + 208971104256z`. -/
def route11r22299 : Chain :=
  ⟨⟨26305064722, 208971104256⟩, 17,
    [⟨⟨6928082875, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6158295883, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9731628091, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r22299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26305064722 208971104256 :=
  path (face J) hinv route11r22299 (by decide +kernel)

/-- Row (2,11), `t = 22300 + 177147z`: buyer `26306244370 + 208971104256z`. -/
def route11r22300 : Chain :=
  ⟨⟨26306244370, 208971104256⟩, 17,
    [⟨⟨4866032242, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2598147595, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨19464129010, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r22300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26306244370 208971104256 :=
  path (face J) hinv route11r22300 (by decide +kernel)

/-- Row (2,11), `t = 22416 + 177147z`: buyer `26443083538 + 208971104256z`. -/
def route11r22416 : Chain :=
  ⟨⟨26443083538, 208971104256⟩, 17,
    [⟨⟨19565377003, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12381215122, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6964433524, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r22416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26443083538 208971104256 :=
  path (face J) hinv route11r22416 (by decide +kernel)

/-- Row (2,11), `t = 22514 + 177147z`: buyer `26558689042 + 208971104256z`. -/
def route11r22514 : Chain :=
  ⟨⟨26558689042, 208971104256⟩, 17,
    [⟨⟨4663254043, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨19650914155, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r22514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26558689042 208971104256 :=
  path (face J) hinv route11r22514 (by decide +kernel)

/-- Row (2,11), `t = 22741 + 177147z`: buyer `26826469138 + 208971104256z`. -/
def route11r22741 : Chain :=
  ⟨⟨26826469138, 208971104256⟩, 17,
    [⟨⟨14130814996, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨19849046059, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r22741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26826469138 208971104256 :=
  path (face J) hinv route11r22741 (by decide +kernel)

/-- Row (2,11), `t = 22764 + 177147z`: buyer `26853601042 + 208971104256z`. -/
def route11r22764 : Chain :=
  ⟨⟨26853601042, 208971104256⟩, 17,
    [⟨⟨22657725874, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14901840820, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨19869121099, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r22764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26853601042 208971104256 :=
  path (face J) hinv route11r22764 (by decide +kernel)

/-- Row (2,11), `t = 22799 + 177147z`: buyer `26894888722 + 208971104256z`. -/
def route11r22799 : Chain :=
  ⟨⟨26894888722, 208971104256⟩, 17,
    [⟨⟨23906567755, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨9949835035, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r22799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26894888722 208971104256 :=
  path (face J) hinv route11r22799 (by decide +kernel)

/-- Row (2,11), `t = 22804 + 177147z`: buyer `26900786962 + 208971104256z`. -/
def route11r22804 : Chain :=
  ⟨⟨26900786962, 208971104256⟩, 17,
    [⟨⟨14928025627, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨1260974386, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9952017067, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9952017076, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11196019243, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r22804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26900786962 208971104256 :=
  path (face J) hinv route11r22804 (by decide +kernel)

/-- Row (2,11), `t = 22846 + 177147z`: buyer `26950332178 + 208971104256z`. -/
def route11r22846 : Chain :=
  ⟨⟨26950332178, 208971104256⟩, 17,
    [⟨⟨4985173234, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1051559947, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1774507474, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨19940692978, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r22846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26950332178 208971104256 :=
  path (face J) hinv route11r22846 (by decide +kernel)

/-- Row (2,11), `t = 22938 + 177147z`: buyer `27058859794 + 208971104256z`. -/
def route11r22938 : Chain :=
  ⟨⟨27058859794, 208971104256⟩, 17,
    [⟨⟨5005248283, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r22938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27058859794 208971104256 :=
  path (face J) hinv route11r22938 (by decide +kernel)

/-- Row (2,11), `t = 23000 + 177147z`: buyer `27131997970 + 208971104256z`. -/
def route11r23000 : Chain :=
  ⟨⟨27131997970, 208971104256⟩, 17,
    [⟨⟨2260999828, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨10037554219, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10037554228, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r23000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27131997970 208971104256 :=
  path (face J) hinv route11r23000 (by decide +kernel)

/-- Row (2,11), `t = 23037 + 177147z`: buyer `27175644946 + 208971104256z`. -/
def route11r23037 : Chain :=
  ⟨⟨27175644946, 208971104256⟩, 17,
    [⟨⟨4241405332, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨20107403083, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r23037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27175644946 208971104256 :=
  path (face J) hinv route11r23037 (by decide +kernel)

/-- Row (2,11), `t = 23046 + 177147z`: buyer `27186261778 + 208971104256z`. -/
def route11r23046 : Chain :=
  ⟨⟨27186261778, 208971104256⟩, 17,
    [⟨⟨14320335403, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1060765588, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10057629268, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨21480503131, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r23046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27186261778 208971104256 :=
  path (face J) hinv route11r23046 (by decide +kernel)

/-- Row (2,11), `t = 23209 + 177147z`: buyer `27378544402 + 208971104256z`. -/
def route11r23209 : Chain :=
  ⟨⟨27378544402, 208971104256⟩, 17,
    [⟨⟨20257529419, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11394860338, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨17092290484, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r23209_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27378544402 208971104256 :=
  path (face J) hinv route11r23209 (by decide +kernel)

/-- Row (2,11), `t = 23227 + 177147z`: buyer `27399778066 + 208971104256z`. -/
def route11r23227 : Chain :=
  ⟨⟨27399778066, 208971104256⟩, 17,
    [⟨⟨25658319835, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨158384683, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨10136620180, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r23227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27399778066 208971104256 :=
  path (face J) hinv route11r23227 (by decide +kernel)

/-- Row (2,11), `t = 23310 + 177147z`: buyer `27497688850 + 208971104256z`. -/
def route11r23310 : Chain :=
  ⟨⟨27497688850, 208971104256⟩, 17,
    [⟨⟨8147463346, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨9656252884, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨20345685067, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r23310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27497688850 208971104256 :=
  path (face J) hinv route11r23310 (by decide +kernel)

/-- Row (2,11), `t = 23534 + 177147z`: buyer `27761930002 + 208971104256z`. -/
def route11r23534 : Chain :=
  ⟨⟨27761930002, 208971104256⟩, 17,
    [⟨⟨13176072244, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨20541198484, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨23108848660, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨2567649682, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6169317778, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r23534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27761930002 208971104256 :=
  path (face J) hinv route11r23534 (by decide +kernel)

/-- Row (2,11), `t = 23560 + 177147z`: buyer `27792600850 + 208971104256z`. -/
def route11r23560 : Chain :=
  ⟨⟨27792600850, 208971104256⟩, 17,
    [⟨⟨21959585812, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨8234844715, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨9759815956, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨304994251, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨20563892011, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r23560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27792600850 208971104256 :=
  path (face J) hinv route11r23560 (by decide +kernel)

/-- Row (2,11), `t = 23613 + 177147z`: buyer `27855122194 + 208971104256z`. -/
def route11r23613 : Chain :=
  ⟨⟨27855122194, 208971104256⟩, 17,
    [⟨⟨5152537963, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨515835595, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨6190027147, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨20610151867, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨22008985435, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r23613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27855122194 208971104256 :=
  path (face J) hinv route11r23613 (by decide +kernel)

/-- Row (2,11), `t = 23672 + 177147z`: buyer `27924721426 + 208971104256z`. -/
def route11r23672 : Chain :=
  ⟨⟨27924721426, 208971104256⟩, 17,
    [⟨⟨12410987284, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3874059154, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2905544404, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨20661648724, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r23672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27924721426 208971104256 :=
  path (face J) hinv route11r23672 (by decide +kernel)

/-- Row (2,11), `t = 24046 + 177147z`: buyer `28365909778 + 208971104256z`. -/
def route11r24046 : Chain :=
  ⟨⟨28365909778, 208971104256⟩, 17,
    [⟨⟨7470856882, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10494043147, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10494043156, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r24046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28365909778 208971104256 :=
  path (face J) hinv route11r24046 (by decide +kernel)

/-- Row (2,11), `t = 24152 + 177147z`: buyer `28490952466 + 208971104256z`. -/
def route11r24152 : Chain :=
  ⟨⟨28490952466, 208971104256⟩, 17,
    [⟨⟨21080606059, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10005053266, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r24152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28490952466 208971104256 :=
  path (face J) hinv route11r24152 (by decide +kernel)

/-- Row (2,11), `t = 24195 + 177147z`: buyer `28541677330 + 208971104256z`. -/
def route11r24195 : Chain :=
  ⟨⟨28541677330, 208971104256⟩, 17,
    [⟨⟨24082040242, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨26727642955, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨21118137652, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r24195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28541677330 208971104256 :=
  path (face J) hinv route11r24195 (by decide +kernel)

/-- Row (2,11), `t = 24231 + 177147z`: buyer `28584144658 + 208971104256z`. -/
def route11r24231 : Chain :=
  ⟨⟨28584144658, 208971104256⟩, 17,
    [⟨⟨26767411147, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨21149559451, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r24231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28584144658 208971104256 :=
  path (face J) hinv route11r24231 (by decide +kernel)

/-- Row (2,11), `t = 24316 + 177147z`: buyer `28684414738 + 208971104256z`. -/
def route11r24316 : Chain :=
  ⟨⟨28684414738, 208971104256⟩, 17,
    [⟨⟨24202474930, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨20145981259, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨21223749835, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨2238442363, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r24316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28684414738 208971104256 :=
  path (face J) hinv route11r24316 (by decide +kernel)

/-- Row (2,11), `t = 24379 + 177147z`: buyer `28758732562 + 208971104256z`. -/
def route11r24379 : Chain :=
  ⟨⟨28758732562, 208971104256⟩, 17,
    [⟨⟨24265180594, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨3787158196, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨21278737963, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r24379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28758732562 208971104256 :=
  path (face J) hinv route11r24379 (by decide +kernel)

/-- Row (2,11), `t = 24399 + 177147z`: buyer `28782325522 + 208971104256z`. -/
def route11r24399 : Chain :=
  ⟨⟨28782325522, 208971104256⟩, 17,
    [⟨⟨24285087154, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21296194507, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1123041556, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨23958218836, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r24399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28782325522 208971104256 :=
  path (face J) hinv route11r24399 (by decide +kernel)

/-- Row (2,11), `t = 24423 + 177147z`: buyer `28810637074 + 208971104256z`. -/
def route11r24423 : Chain :=
  ⟨⟨28810637074, 208971104256⟩, 17,
    [⟨⟨5329285588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨711373771, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨70259122, 509607936⟩, true, 21, 21⟩,
     ⟨⟨5995446292, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨22763960155, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r24423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28810637074 208971104256 :=
  path (face J) hinv route11r24423 (by decide +kernel)

/-- Row (2,11), `t = 24504 + 177147z`: buyer `28906188562 + 208971104256z`. -/
def route11r24504 : Chain :=
  ⟨⟨28906188562, 208971104256⟩, 17,
    [⟨⟨15226305067, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨535299787, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨668370043, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨9022995604, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨22839457627, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r24504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28906188562 208971104256 :=
  path (face J) hinv route11r24504 (by decide +kernel)

/-- Row (2,11), `t = 24711 + 177147z`: buyer `29150375698 + 208971104256z`. -/
def route11r24711 : Chain :=
  ⟨⟨29150375698, 208971104256⟩, 17,
    [⟨⟨13835041588, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨7677465202, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5392129195, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21568516786, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r24711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29150375698 208971104256 :=
  path (face J) hinv route11r24711 (by decide +kernel)

/-- Row (2,11), `t = 24741 + 177147z`: buyer `29185765138 + 208971104256z`. -/
def route11r24741 : Chain :=
  ⟨⟨29185765138, 208971104256⟩, 17,
    [⟨⟨18220529458, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨6073509835, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨21594701620, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r24741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29185765138 208971104256 :=
  path (face J) hinv route11r24741 (by decide +kernel)

/-- Row (2,11), `t = 24760 + 177147z`: buyer `29208178450 + 208971104256z`. -/
def route11r24760 : Chain :=
  ⟨⟨29208178450, 208971104256⟩, 17,
    [⟨⟨5402821330, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6837945778, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨16208465707, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨6078174004, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r24760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29208178450 208971104256 :=
  path (face J) hinv route11r24760 (by decide +kernel)

/-- Row (2,11), `t = 24800 + 177147z`: buyer `29255364370 + 208971104256z`. -/
def route11r24800 : Chain :=
  ⟨⟨29255364370, 208971104256⟩, 17,
    [⟨⟨2437947028, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨15410233108, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨10273488724, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨21646198459, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r24800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29255364370 208971104256 :=
  path (face J) hinv route11r24800 (by decide +kernel)

/-- Row (2,11), `t = 24856 + 177147z`: buyer `29321424658 + 208971104256z`. -/
def route11r24856 : Chain :=
  ⟨⟨29321424658, 208971104256⟩, 17,
    [⟨⟨23167545364, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨1716114484, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨21695076811, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r24856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29321424658 208971104256 :=
  path (face J) hinv route11r24856 (by decide +kernel)

/-- Row (2,11), `t = 24865 + 177147z`: buyer `29332041490 + 208971104256z`. -/
def route11r24865 : Chain :=
  ⟨⟨29332041490, 208971104256⟩, 17,
    [⟨⟨24748910002, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨3862655668, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1356433300, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10851466132, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r24865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29332041490 208971104256 :=
  path (face J) hinv route11r24865 (by decide +kernel)

/-- Row (2,11), `t = 24909 + 177147z`: buyer `29383946002 + 208971104256z`. -/
def route11r24909 : Chain :=
  ⟨⟨29383946002, 208971104256⟩, 17,
    [⟨⟨18344252827, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨10318642219, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨10870668379, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2293031602, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨23216944987, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r24909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29383946002 208971104256 :=
  path (face J) hinv route11r24909 (by decide +kernel)

/-- Row (2,11), `t = 24949 + 177147z`: buyer `29431131922 + 208971104256z`. -/
def route11r24949 : Chain :=
  ⟨⟨29431131922, 208971104256⟩, 17,
    [⟨⟨21776249746, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨2722031218, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12249140500, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16332187348, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r24949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29431131922 208971104256 :=
  path (face J) hinv route11r24949 (by decide +kernel)

/-- Row (2,11), `t = 24991 + 177147z`: buyer `29480677138 + 208971104256z`. -/
def route11r24991 : Chain :=
  ⟨⟨29480677138, 208971104256⟩, 17,
    [⟨⟨24874321330, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21812908555, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1150290100, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨21812908564, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r24991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29480677138 208971104256 :=
  path (face J) hinv route11r24991 (by decide +kernel)

/-- Row (2,11), `t = 24999 + 177147z`: buyer `29490114322 + 208971104256z`. -/
def route11r24999 : Chain :=
  ⟨⟨29490114322, 208971104256⟩, 17,
    [⟨⟨13996284724, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨16364918386, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨10909945522, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2301316651, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨13807899892, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r24999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29490114322 208971104256 :=
  path (face J) hinv route11r24999 (by decide +kernel)

/-- Row (2,11), `t = 25035 + 177147z`: buyer `29532581650 + 208971104256z`. -/
def route11r25035 : Chain :=
  ⟨⟨29532581650, 208971104256⟩, 17,
    [⟨⟨13827783979, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨2731414123, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r25035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29532581650 208971104256 :=
  path (face J) hinv route11r25035 (by decide +kernel)

/-- Row (2,11), `t = 25234 + 177147z`: buyer `29767331602 + 208971104256z`. -/
def route11r25234 : Chain :=
  ⟨⟨29767331602, 208971104256⟩, 17,
    [⟨⟨25116186034, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨8259377140, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2753125723, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22025005714, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r25234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29767331602 208971104256 :=
  path (face J) hinv route11r25234 (by decide +kernel)

/-- Row (2,11), `t = 25529 + 177147z`: buyer `30115327762 + 208971104256z`. -/
def route11r25529 : Chain :=
  ⟨⟨30115327762, 208971104256⟩, 17,
    [⟨⟨2509610644, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨881289883, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨11141244955, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r25529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30115327762 208971104256 :=
  path (face J) hinv route11r25529 (by decide +kernel)

/-- Row (2,11), `t = 25673 + 177147z`: buyer `30285197074 + 208971104256z`. -/
def route11r25673 : Chain :=
  ⟨⟨30285197074, 208971104256⟩, 17,
    [⟨⟨2523766420, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨2801022139, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14180174578, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r25673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30285197074 208971104256 :=
  path (face J) hinv route11r25673 (by decide +kernel)

/-- Row (2,11), `t = 25971 + 177147z`: buyer `30636732178 + 208971104256z`. -/
def route11r25971 : Chain :=
  ⟨⟨30636732178, 208971104256⟩, 17,
    [⟨⟨25501814731, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨354191860, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1593863371, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨22668279787, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r25971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30636732178 208971104256 :=
  path (face J) hinv route11r25971 (by decide +kernel)

/-- Row (2,11), `t = 26053 + 177147z`: buyer `30733463314 + 208971104256z`. -/
def route11r26053 : Chain :=
  ⟨⟨30733463314, 208971104256⟩, 17,
    [⟨⟨14390062354, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨6070807540, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2131861051, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨22739851666, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r26053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30733463314 208971104256 :=
  path (face J) hinv route11r26053 (by decide +kernel)

/-- Row (2,11), `t = 26267 + 177147z`: buyer `30985907986 + 208971104256z`. -/
def route11r26267 : Chain :=
  ⟨⟨30985907986, 208971104256⟩, 17,
    [⟨⟨12241346347, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨604510930, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨22926636811, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨19344349810, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r26267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30985907986 208971104256 :=
  path (face J) hinv route11r26267 (by decide +kernel)

/-- Row (2,11), `t = 26415 + 177147z`: buyer `31160495890 + 208971104256z`. -/
def route11r26415 : Chain :=
  ⟨⟨31160495890, 208971104256⟩, 17,
    [⟨⟨23055815323, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r26415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31160495890 208971104256 :=
  path (face J) hinv route11r26415 (by decide +kernel)

/-- Row (2,11), `t = 26599 + 177147z`: buyer `31377551122 + 208971104256z`. -/
def route11r26599 : Chain :=
  ⟨⟨31377551122, 208971104256⟩, 17,
    [⟨⟨26474808754, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨8706155860, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨17412312628, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨1836454843, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨23216415634, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r26599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31377551122 208971104256 :=
  path (face J) hinv route11r26599 (by decide +kernel)

/-- Row (2,11), `t = 26872 + 177147z`: buyer `31699595026 + 208971104256z`. -/
def route11r26872 : Chain :=
  ⟨⟨31699595026, 208971104256⟩, 17,
    [⟨⟨5565909682, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2931837202, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r26872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31699595026 208971104256 :=
  path (face J) hinv route11r26872 (by decide +kernel)

/-- Row (2,11), `t = 26989 + 177147z`: buyer `31837613842 + 208971104256z`. -/
def route11r26989 : Chain :=
  ⟨⟨31837613842, 208971104256⟩, 17,
    [⟨⟨25155645499, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨9938032786, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨29814098356, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨6288911371, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5590143451, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨11778409234, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r26989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31837613842 208971104256 :=
  path (face J) hinv route11r26989 (by decide +kernel)

/-- Row (2,11), `t = 27313 + 177147z`: buyer `32219819794 + 208971104256z`. -/
def route11r27313 : Chain :=
  ⟨⟨32219819794, 208971104256⟩, 17,
    [⟨⟨11314504603, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1510304050, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5959903627, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23839614667, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r27313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32219819794 208971104256 :=
  path (face J) hinv route11r27313 (by decide +kernel)

/-- Row (2,11), `t = 27336 + 177147z`: buyer `32246951698 + 208971104256z`. -/
def route11r27336 : Chain :=
  ⟨⟨32246951698, 208971104256⟩, 17,
    [⟨⟨10065806578, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨17894767348, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨9330715, 60466176⟩, false, 10, 10⟩,
     ⟨⟨23859689707, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r27336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32246951698 208971104256 :=
  path (face J) hinv route11r27336 (by decide +kernel)

/-- Row (2,11), `t = 27363 + 177147z`: buyer `32278802194 + 208971104256z`. -/
def route11r27363 : Chain :=
  ⟨⟨32278802194, 208971104256⟩, 17,
    [⟨⟨23883256027, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨9339931, 60466176⟩, false, 10, 10⟩,
     ⟨⟨17912442043, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r27363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32278802194 208971104256 :=
  path (face J) hinv route11r27363 (by decide +kernel)

/-- Row (2,11), `t = 27444 + 177147z`: buyer `32374353682 + 208971104256z`. -/
def route11r27444 : Chain :=
  ⟨⟨32374353682, 208971104256⟩, 17,
    [⟨⟨20211149620, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨23953955851, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5988488779, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6737049874, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r27444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32374353682 208971104256 :=
  path (face J) hinv route11r27444 (by decide +kernel)

/-- Row (2,11), `t = 27461 + 177147z`: buyer `32394407698 + 208971104256z`. -/
def route11r27461 : Chain :=
  ⟨⟨32394407698, 208971104256⟩, 17,
    [⟨⟨28795029067, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨23968793179, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r27461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32394407698 208971104256 :=
  path (face J) hinv route11r27461 (by decide +kernel)

/-- Row (2,11), `t = 27609 + 177147z`: buyer `32568995602 + 208971104256z`. -/
def route11r27609 : Chain :=
  ⟨⟨32568995602, 208971104256⟩, 17,
    [⟨⟨24097971691, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r27609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32568995602 208971104256 :=
  path (face J) hinv route11r27609 (by decide +kernel)

/-- Row (2,11), `t = 27691 + 177147z`: buyer `32665726738 + 208971104256z`. -/
def route11r27691 : Chain :=
  ⟨⟨32665726738, 208971104256⟩, 17,
    [⟨⟨8603318962, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3021192955, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3021192946, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r27691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32665726738 208971104256 :=
  path (face J) hinv route11r27691 (by decide +kernel)

/-- Row (2,11), `t = 27769 + 177147z`: buyer `32757739282 + 208971104256z`. -/
def route11r27769 : Chain :=
  ⟨⟨32757739282, 208971104256⟩, 17,
    [⟨⟨5751701812, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨958617010, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨6059406034, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r27769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32757739282 208971104256 :=
  path (face J) hinv route11r27769 (by decide +kernel)

/-- Row (2,11), `t = 27822 + 177147z`: buyer `32820260626 + 208971104256z`. -/
def route11r27822 : Chain :=
  ⟨⟨32820260626, 208971104256⟩, 17,
    [⟨⟨5762679499, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3414921202, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨853730299, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨12141942004, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r27822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32820260626 208971104256 :=
  path (face J) hinv route11r27822 (by decide +kernel)

/-- Row (2,11), `t = 28033 + 177147z`: buyer `33069166354 + 208971104256z`. -/
def route11r28033 : Chain :=
  ⟨⟨33069166354, 208971104256⟩, 17,
    [⟨⟨23225532436, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨6117012667, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r28033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33069166354 208971104256 :=
  path (face J) hinv route11r28033 (by decide +kernel)

/-- Row (2,11), `t = 28042 + 177147z`: buyer `33079783186 + 208971104256z`. -/
def route11r28042 : Chain :=
  ⟨⟨33079783186, 208971104256⟩, 17,
    [⟨⟨11616494491, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1452061810, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1290721618, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨6118976530, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r28042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33079783186 208971104256 :=
  path (face J) hinv route11r28042 (by decide +kernel)

/-- Row (2,11), `t = 28086 + 177147z`: buyer `33131687698 + 208971104256z`. -/
def route11r28086 : Chain :=
  ⟨⟨33131687698, 208971104256⟩, 17,
    [⟨⟨15512962123, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨12257155243, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24514310539, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r28086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33131687698 208971104256 :=
  path (face J) hinv route11r28086 (by decide +kernel)

/-- Row (2,11), `t = 28095 + 177147z`: buyer `33142304530 + 208971104256z`. -/
def route11r28095 : Chain :=
  ⟨⟨33142304530, 208971104256⟩, 17,
    [⟨⟨3448429588, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨12261082996, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r28095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33142304530 208971104256 :=
  path (face J) hinv route11r28095 (by decide +kernel)

/-- Row (2,11), `t = 28221 + 177147z`: buyer `33290940178 + 208971104256z`. -/
def route11r28221 : Chain :=
  ⟨⟨33290940178, 208971104256⟩, 17,
    [⟨⟨18474106699, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨10391685067, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨24632142292, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r28221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33290940178 208971104256 :=
  path (face J) hinv route11r28221 (by decide +kernel)

/-- Row (2,11), `t = 28243 + 177147z`: buyer `33316892434 + 208971104256z`. -/
def route11r28243 : Chain :=
  ⟨⟨33316892434, 208971104256⟩, 17,
    [⟨⟨27732762523, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨24651344404, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨3081417931, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2311063435, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9244254187, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r28243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33316892434 208971104256 :=
  path (face J) hinv route11r28243 (by decide +kernel)

/-- Row (2,11), `t = 28487 + 177147z`: buyer `33604726546 + 208971104256z`. -/
def route11r28487 : Chain :=
  ⟨⟨33604726546, 208971104256⟩, 17,
    [⟨⟨6216078610, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24864314482, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r28487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33604726546 208971104256 :=
  path (face J) hinv route11r28487 (by decide +kernel)

/-- Row (2,11), `t = 28609 + 177147z`: buyer `33748643602 + 208971104256z`. -/
def route11r28609 : Chain :=
  ⟨⟨33748643602, 208971104256⟩, 17,
    [⟨⟨26665594939, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨24970799467, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r28609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33748643602 208971104256 :=
  path (face J) hinv route11r28609 (by decide +kernel)

/-- Row (2,11), `t = 28632 + 177147z`: buyer `33775775506 + 208971104256z`. -/
def route11r28632 : Chain :=
  ⟨⟨33775775506, 208971104256⟩, 17,
    [⟨⟨18743155858, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24990874507, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r28632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33775775506 208971104256 :=
  path (face J) hinv route11r28632 (by decide +kernel)

/-- Row (2,11), `t = 28690 + 177147z`: buyer `33844195090 + 208971104256z`. -/
def route11r28690 : Chain :=
  ⟨⟨33844195090, 208971104256⟩, 17,
    [⟨⟨28556039602, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨23769859915, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨5282191099, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨12520749259, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r28690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33844195090 208971104256 :=
  path (face J) hinv route11r28690 (by decide +kernel)

/-- Row (2,11), `t = 28754 + 177147z`: buyer `33919692562 + 208971104256z`. -/
def route11r28754 : Chain :=
  ⟨⟨33919692562, 208971104256⟩, 17,
    [⟨⟨2826641044, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨12548679796, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨25097359762, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨7058632411, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7537709458, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r28754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33919692562 208971104256 :=
  path (face J) hinv route11r28754 (by decide +kernel)

/-- Row (2,11), `t = 28759 + 177147z`: buyer `33925590802 + 208971104256z`. -/
def route11r28759 : Chain :=
  ⟨⟨33925590802, 208971104256⟩, 17,
    [⟨⟨3137715451, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12550861819, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r28759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33925590802 208971104256 :=
  path (face J) hinv route11r28759 (by decide +kernel)

/-- Row (2,11), `t = 28767 + 177147z`: buyer `33935027986 + 208971104256z`. -/
def route11r28767 : Chain :=
  ⟨⟨33935027986, 208971104256⟩, 17,
    [⟨⟨11916827371, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨12554353108, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨25108706260, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r28767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33935027986 208971104256 :=
  path (face J) hinv route11r28767 (by decide +kernel)

/-- Row (2,11), `t = 28923 + 177147z`: buyer `34119053074 + 208971104256z`. -/
def route11r28923 : Chain :=
  ⟨⟨34119053074, 208971104256⟩, 17,
    [⟨⟨3993816907, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3155608468, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1577804212, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r28923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34119053074 208971104256 :=
  path (face J) hinv route11r28923 (by decide +kernel)

/-- Row (2,11), `t = 29026 + 177147z`: buyer `34240556818 + 208971104256z`. -/
def route11r29026 : Chain :=
  ⟨⟨34240556818, 208971104256⟩, 17,
    [⟨⟨12667384306, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2254522258, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨10145350162, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨18036178075, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r29026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34240556818 208971104256 :=
  path (face J) hinv route11r29026 (by decide +kernel)

/-- Row (2,11), `t = 29032 + 177147z`: buyer `34247634706 + 208971104256z`. -/
def route11r29032 : Chain :=
  ⟨⟨34247634706, 208971104256⟩, 17,
    [⟨⟨28896441778, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨10690314868, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨12670002811, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r29032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34247634706 208971104256 :=
  path (face J) hinv route11r29032 (by decide +kernel)

/-- Row (2,11), `t = 29139 + 177147z`: buyer `34373857042 + 208971104256z`. -/
def route11r29139 : Chain :=
  ⟨⟨34373857042, 208971104256⟩, 17,
    [⟨⟨25433398162, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3394948843, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨167651794, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨14306286484, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r29139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34373857042 208971104256 :=
  path (face J) hinv route11r29139 (by decide +kernel)

/-- Row (2,11), `t = 29202 + 177147z`: buyer `34448174866 + 208971104256z`. -/
def route11r29202 : Chain :=
  ⟨⟨34448174866, 208971104256⟩, 17,
    [⟨⟨2688228244, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4536385300, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨1593024148, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7168608658, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨27218311003, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r29202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34448174866 208971104256 :=
  path (face J) hinv route11r29202 (by decide +kernel)

/-- Row (2,11), `t = 29253 + 177147z`: buyer `34508336914 + 208971104256z`. -/
def route11r29253 : Chain :=
  ⟨⟨34508336914, 208971104256⟩, 17,
    [⟨⟨8078769307, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨8078769298, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨1009846162, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1595806219, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨28724513131, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r29253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34508336914 208971104256 :=
  path (face J) hinv route11r29253 (by decide +kernel)

/-- Row (2,11), `t = 29256 + 177147z`: buyer `34511875858 + 208971104256z`. -/
def route11r29256 : Chain :=
  ⟨⟨34511875858, 208971104256⟩, 17,
    [⟨⟨1595969938, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨598488724, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨7181864731, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r29256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34511875858 208971104256 :=
  path (face J) hinv route11r29256 (by decide +kernel)

/-- Row (2,11), `t = 29311 + 177147z`: buyer `34576756498 + 208971104256z`. -/
def route11r29311 : Chain :=
  ⟨⟨34576756498, 208971104256⟩, 17,
    [⟨⟨3035545147, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4047393547, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨12791762290, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3197940571, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r29311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34576756498 208971104256 :=
  path (face J) hinv route11r29311 (by decide +kernel)

/-- Row (2,11), `t = 29544 + 177147z`: buyer `34851614482 + 208971104256z`. -/
def route11r29544 : Chain :=
  ⟨⟨34851614482, 208971104256⟩, 17,
    [⟨⟨25786893403, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨2039783572, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨5439422836, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r29544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34851614482 208971104256 :=
  path (face J) hinv route11r29544 (by decide +kernel)

/-- Row (2,11), `t = 29568 + 177147z`: buyer `34879926034 + 208971104256z`. -/
def route11r29568 : Chain :=
  ⟨⟨34879926034, 208971104256⟩, 17,
    [⟨⟨18372965131, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨25807841227, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨3444930955, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨25807841236, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8165762290, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r29568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34879926034 208971104256 :=
  path (face J) hinv route11r29568 (by decide +kernel)

/-- Row (2,11), `t = 29671 + 177147z`: buyer `35001429778 + 208971104256z`. -/
def route11r29671 : Chain :=
  ⟨⟨35001429778, 208971104256⟩, 17,
    [⟨⟨29134960363, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨3456931339, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨6474435643, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r29671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35001429778 208971104256 :=
  path (face J) hinv route11r29671 (by decide +kernel)

/-- Row (2,11), `t = 29769 + 177147z`: buyer `35117035282 + 208971104256z`. -/
def route11r29769 : Chain :=
  ⟨⟨35117035282, 208971104256⟩, 17,
    [⟨⟨10961696107, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨650315467, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨6495819922, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨29231189659, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨27746793307, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r29769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35117035282 208971104256 :=
  path (face J) hinv route11r29769 (by decide +kernel)

/-- Row (2,11), `t = 29782 + 177147z`: buyer `35132370706 + 208971104256z`. -/
def route11r29782 : Chain :=
  ⟨⟨35132370706, 208971104256⟩, 17,
    [⟨⟨27758910187, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨9747984916, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6498656587, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12997313227, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r29782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35132370706 208971104256 :=
  path (face J) hinv route11r29782 (by decide +kernel)

/-- Row (2,11), `t = 29861 + 177147z`: buyer `35225562898 + 208971104256z`. -/
def route11r29861 : Chain :=
  ⟨⟨35225562898, 208971104256⟩, 17,
    [⟨⟨2935463572, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨1628973739, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6515894962, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7827902866, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r29861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35225562898 208971104256 :=
  path (face J) hinv route11r29861 (by decide +kernel)

/-- Row (2,11), `t = 29906 + 177147z`: buyer `35278647058 + 208971104256z`. -/
def route11r29906 : Chain :=
  ⟨⟨35278647058, 208971104256⟩, 17,
    [⟨⟨19577142802, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨203928571, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨611785675, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨917678539, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨7839699346, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r29906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35278647058 208971104256 :=
  path (face J) hinv route11r29906 (by decide +kernel)

/-- Row (2,11), `t = 30049 + 177147z`: buyer `35447336722 + 208971104256z`. -/
def route11r30049 : Chain :=
  ⟨⟨35447336722, 208971104256⟩, 17,
    [⟨⟨29908690354, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨13113835732, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨518662450, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨14753065204, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r30049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35447336722 208971104256 :=
  path (face J) hinv route11r30049 (by decide +kernel)

/-- Row (2,11), `t = 30219 + 177147z`: buyer `35647876882 + 208971104256z`. -/
def route11r30219 : Chain :=
  ⟨⟨35647876882, 208971104256⟩, 17,
    [⟨⟨18777482443, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1564790203, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13188026098, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r30219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35647876882 208971104256 :=
  path (face J) hinv route11r30219 (by decide +kernel)

/-- Row (2,11), `t = 30409 + 177147z`: buyer `35872010002 + 208971104256z`. -/
def route11r30409 : Chain :=
  ⟨⟨35872010002, 208971104256⟩, 17,
    [⟨⟨26541889435, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10089002827, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨14171658292, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨22394719243, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r30409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35872010002 208971104256 :=
  path (face J) hinv route11r30409 (by decide +kernel)

/-- Row (2,11), `t = 30435 + 177147z`: buyer `35902680850 + 208971104256z`. -/
def route11r30435 : Chain :=
  ⟨⟨35902680850, 208971104256⟩, 17,
    [⟨⟨6641145739, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1867822219, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨26564583124, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨9455850100, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r30435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35902680850 208971104256 :=
  path (face J) hinv route11r30435 (by decide +kernel)

/-- Row (2,11), `t = 30468 + 177147z`: buyer `35941609234 + 208971104256z`. -/
def route11r30468 : Chain :=
  ⟨⟨35941609234, 208971104256⟩, 17,
    [⟨⟨26593386283, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨29917559602, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r30468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35941609234 208971104256 :=
  path (face J) hinv route11r30468 (by decide +kernel)

/-- Row (2,11), `t = 30490 + 177147z`: buyer `35967561490 + 208971104256z`. -/
def route11r30490 : Chain :=
  ⟨⟨35967561490, 208971104256⟩, 17,
    [⟨⟨9472937995, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6653147131, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r30490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35967561490 208971104256 :=
  path (face J) hinv route11r30490 (by decide +kernel)

/-- Row (2,11), `t = 30601 + 177147z`: buyer `36098502418 + 208971104256z`. -/
def route11r30601 : Chain :=
  ⟨⟨36098502418, 208971104256⟩, 17,
    [⟨⟨30458111410, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨4753712251, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨176063410, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨13354736203, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r30601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36098502418 208971104256 :=
  path (face J) hinv route11r30601 (by decide +kernel)

/-- Row (2,11), `t = 30928 + 177147z`: buyer `36484247314 + 208971104256z`. -/
def route11r30928 : Chain :=
  ⟨⟨36484247314, 208971104256⟩, 17,
    [⟨⟨30783583666, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨10810147348, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨8541351028, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨14413530034, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨26994887092, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r30928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36484247314 208971104256 :=
  path (face J) hinv route11r30928 (by decide +kernel)

/-- Row (2,11), `t = 30951 + 177147z`: buyer `36511379218 + 208971104256z`. -/
def route11r30951 : Chain :=
  ⟨⟨36511379218, 208971104256⟩, 17,
    [⟨⟨6410777140, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1424617138, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨18255689650, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨901515538, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨27014962132, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r30951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36511379218 208971104256 :=
  path (face J) hinv route11r30951 (by decide +kernel)

/-- Row (2,11), `t = 31006 + 177147z`: buyer `36576259858 + 208971104256z`. -/
def route11r31006 : Chain :=
  ⟨⟨36576259858, 208971104256⟩, 17,
    [⟨⟨7611459643, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13531483819, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨25688676331, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r31006_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36576259858 208971104256 :=
  path (face J) hinv route11r31006 (by decide +kernel)

/-- Row (2,11), `t = 31056 + 177147z`: buyer `36635242258 + 208971104256z`. -/
def route11r31056 : Chain :=
  ⟨⟨36635242258, 208971104256⟩, 17,
    [⟨⟨17387429428, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨27106609042, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨847081531, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11435600692, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r31056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36635242258 208971104256 :=
  path (face J) hinv route11r31056 (by decide +kernel)

/-- Row (2,11), `t = 31147 + 177147z`: buyer `36742590226 + 208971104256z`. -/
def route11r31147 : Chain :=
  ⟨⟨36742590226, 208971104256⟩, 17,
    [⟨⟨25805495467, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨13593017746, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨27186036436, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨13593018187, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r31147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36742590226 208971104256 :=
  path (face J) hinv route11r31147 (by decide +kernel)

/-- Row (2,11), `t = 31191 + 177147z`: buyer `36794494738 + 208971104256z`. -/
def route11r31191 : Chain :=
  ⟨⟨36794494738, 208971104256⟩, 17,
    [⟨⟨22970621899, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨170344882, 967458816⟩, false, 14, 14⟩,
     ⟨⟨27224440795, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r31191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36794494738 208971104256 :=
  path (face J) hinv route11r31191 (by decide +kernel)

/-- Row (2,11), `t = 31202 + 177147z`: buyer `36807470866 + 208971104256z`. -/
def route11r31202 : Chain :=
  ⟨⟨36807470866, 208971104256⟩, 17,
    [⟨⟨3067289236, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨27234042004, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9694148788, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10212765643, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨8179437970, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r31202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36807470866 208971104256 :=
  path (face J) hinv route11r31202 (by decide +kernel)

/-- Row (2,11), `t = 31213 + 177147z`: buyer `36820446994 + 208971104256z`. -/
def route11r31213 : Chain :=
  ⟨⟨36820446994, 208971104256⟩, 17,
    [⟨⟨13621821490, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2424391570, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨10909762066, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨19395132571, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r31213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36820446994 208971104256 :=
  path (face J) hinv route11r31213 (by decide +kernel)

/-- Row (2,11), `t = 31444 + 177147z`: buyer `37092945682 + 208971104256z`. -/
def route11r31444 : Chain :=
  ⟨⟨37092945682, 208971104256⟩, 17,
    [⟨⟨23156943346, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨11578471732, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨27445266226, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r31444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37092945682 208971104256 :=
  path (face J) hinv route11r31444 (by decide +kernel)

/-- Row (2,11), `t = 31474 + 177147z`: buyer `37128335122 + 208971104256z`. -/
def route11r31474 : Chain :=
  ⟨⟨37128335122, 208971104256⟩, 17,
    [⟨⟨22001976370, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨36258139, 204073344⟩, false, 7, 7⟩,
     ⟨⟨5150896948, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨27471451060, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r31474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37128335122 208971104256 :=
  path (face J) hinv route11r31474 (by decide +kernel)

/-- Row (2,11), `t = 31548 + 177147z`: buyer `37215629074 + 208971104256z`. -/
def route11r31548 : Chain :=
  ⟨⟨37215629074, 208971104256⟩, 17,
    [⟨⟨31400687026, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨17425150507, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13768020082, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨7351235371, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨20652030235, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r31548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37215629074 208971104256 :=
  path (face J) hinv route11r31548 (by decide +kernel)

/-- Row (2,11), `t = 31560 + 177147z`: buyer `37229784850 + 208971104256z`. -/
def route11r31560 : Chain :=
  ⟨⟨37229784850, 208971104256⟩, 17,
    [⟨⟨27546514219, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2905296427, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨17431778548, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r31560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37229784850 208971104256 :=
  path (face J) hinv route11r31560 (by decide +kernel)

/-- Row (2,11), `t = 31562 + 177147z`: buyer `37232144146 + 208971104256z`. -/
def route11r31562 : Chain :=
  ⟨⟨37232144146, 208971104256⟩, 17,
    [⟨⟨3102678676, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨27548259931, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨5165298802, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨204291595, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨8273809810, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r31562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37232144146 208971104256 :=
  path (face J) hinv route11r31562 (by decide +kernel)

/-- Row (2,11), `t = 31588 + 177147z`: buyer `37262814994 + 208971104256z`. -/
def route11r31588 : Chain :=
  ⟨⟨37262814994, 208971104256⟩, 17,
    [⟨⟨31440500146, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6892738354, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20678215060, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨26170865947, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r31588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37262814994 208971104256 :=
  path (face J) hinv route11r31588 (by decide +kernel)

/-- Row (2,11), `t = 31693 + 177147z`: buyer `37386678034 + 208971104256z`. -/
def route11r31693 : Chain :=
  ⟨⟨37386678034, 208971104256⟩, 17,
    [⟨⟨17744067892, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨15560212690, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨10373475124, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13831300171, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r31693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37386678034 208971104256 :=
  path (face J) hinv route11r31693 (by decide +kernel)

/-- Row (2,11), `t = 31717 + 177147z`: buyer `37414989586 + 208971104256z`. -/
def route11r31717 : Chain :=
  ⟨⟨37414989586, 208971104256⟩, 17,
    [⟨⟨22171845682, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨2919749131, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨5542961428, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨27683548210, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r31717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37414989586 208971104256 :=
  path (face J) hinv route11r31717 (by decide +kernel)

/-- Row (2,11), `t = 31762 + 177147z`: buyer `37468073746 + 208971104256z`. -/
def route11r31762 : Chain :=
  ⟨⟨37468073746, 208971104256⟩, 17,
    [⟨⟨31613687218, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨4385837620, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13861412722, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨35086700971, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r31762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37468073746 208971104256 :=
  path (face J) hinv route11r31762 (by decide +kernel)

/-- Row (2,11), `t = 31768 + 177147z`: buyer `37475151634 + 208971104256z`. -/
def route11r31768 : Chain :=
  ⟨⟨37475151634, 208971104256⟩, 17,
    [⟨⟨15597035092, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨27728062795, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2467499698, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨3466007803, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r31768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37475151634 208971104256 :=
  path (face J) hinv route11r31768 (by decide +kernel)

/-- Row (2,11), `t = 31773 + 177147z`: buyer `37481049874 + 208971104256z`. -/
def route11r31773 : Chain :=
  ⟨⟨37481049874, 208971104256⟩, 17,
    [⟨⟨13866213268, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20799319924, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r31773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37481049874 208971104256 :=
  path (face J) hinv route11r31773 (by decide +kernel)

/-- Row (2,11), `t = 31997 + 177147z`: buyer `37745291026 + 208971104256z`. -/
def route11r31997 : Chain :=
  ⟨⟨37745291026, 208971104256⟩, 17,
    [⟨⟨16775684884, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨184095307, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨27927939988, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r31997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37745291026 208971104256 :=
  path (face J) hinv route11r31997 (by decide +kernel)

/-- Row (2,11), `t = 32010 + 177147z`: buyer `37760626450 + 208971104256z`. -/
def route11r32010 : Chain :=
  ⟨⟨37760626450, 208971104256⟩, 17,
    [⟨⟨17680329874, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨1770029362, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨6630123691, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨27939286747, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r32010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37760626450 208971104256 :=
  path (face J) hinv route11r32010 (by decide +kernel)

/-- Row (2,11), `t = 32056 + 177147z`: buyer `37814890258 + 208971104256z`. -/
def route11r32056 : Chain :=
  ⟨⟨37814890258, 208971104256⟩, 17,
    [⟨⟨27979436827, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r32056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37814890258 208971104256 :=
  path (face J) hinv route11r32056 (by decide +kernel)

/-- Row (2,11), `t = 32082 + 177147z`: buyer `37845561106 + 208971104256z`. -/
def route11r32082 : Chain :=
  ⟨⟨37845561106, 208971104256⟩, 17,
    [⟨⟨31932192178, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨7983048043, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨35440196212, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨5906699371, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨7000532587, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r32082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37845561106 208971104256 :=
  path (face J) hinv route11r32082 (by decide +kernel)

/-- Row (2,11), `t = 32254 + 177147z`: buyer `38048460562 + 208971104256z`. -/
def route11r32254 : Chain :=
  ⟨⟨38048460562, 208971104256⟩, 17,
    [⟨⟨28152256699, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10557096283, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨23753465803, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨11876733307, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r32254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38048460562 208971104256 :=
  path (face J) hinv route11r32254 (by decide +kernel)

/-- Row (2,11), `t = 32766 + 177147z`: buyer `38652440338 + 208971104256z`. -/
def route11r32766 : Chain :=
  ⟨⟨38652440338, 208971104256⟩, 17,
    [⟨⟨20360133163, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨715785931, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨7149786130, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27146844244, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨30540199771, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r32766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38652440338 208971104256 :=
  path (face J) hinv route11r32766 (by decide +kernel)

/-- Row (2,11), `t = 32793 + 177147z`: buyer `38684290834 + 208971104256z`. -/
def route11r32793 : Chain :=
  ⟨⟨38684290834, 208971104256⟩, 17,
    [⟨⟨1910335348, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨17193018196, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨7155677746, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28622710900, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r32793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38684290834 208971104256 :=
  path (face J) hinv route11r32793 (by decide +kernel)

/-- Row (2,11), `t = 32860 + 177147z`: buyer `38763327250 + 208971104256z`. -/
def route11r32860 : Chain :=
  ⟨⟨38763327250, 208971104256⟩, 17,
    [⟨⟨30627814123, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨36299631538, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨21510892756, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨14340595186, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3585148795, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r32860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38763327250 208971104256 :=
  path (face J) hinv route11r32860 (by decide +kernel)

/-- Row (2,11), `t = 32900 + 177147z`: buyer `38810513170 + 208971104256z`. -/
def route11r32900 : Chain :=
  ⟨⟨38810513170, 208971104256⟩, 17,
    [⟨⟨3234209428, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨448689115, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨14358051739, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13628931922, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r32900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38810513170 208971104256 :=
  path (face J) hinv route11r32900 (by decide +kernel)

/-- Row (2,11), `t = 32956 + 177147z`: buyer `38876573458 + 208971104256z`. -/
def route11r32956 : Chain :=
  ⟨⟨38876573458, 208971104256⟩, 17,
    [⟨⟨3413032507, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨12135226699, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨2696717044, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨898905682, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r32956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38876573458 208971104256 :=
  path (face J) hinv route11r32956 (by decide +kernel)

/-- Row (2,11), `t = 32977 + 177147z`: buyer `38901346066 + 208971104256z`. -/
def route11r32977 : Chain :=
  ⟨⟨38901346066, 208971104256⟩, 17,
    [⟨⟨7684216507, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨28783311211, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r32977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38901346066 208971104256 :=
  path (face J) hinv route11r32977 (by decide +kernel)

/-- Row (2,11), `t = 33262 + 177147z`: buyer `39237545746 + 208971104256z`. -/
def route11r33262 : Chain :=
  ⟨⟨39237545746, 208971104256⟩, 17,
    [⟨⟨15501252619, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1839259954, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7750626292, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨5443512562, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨14516033563, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r33262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39237545746 208971104256 :=
  path (face J) hinv route11r33262 (by decide +kernel)

/-- Row (2,11), `t = 33339 + 177147z`: buyer `39328378642 + 208971104256z`. -/
def route11r33339 : Chain :=
  ⟨⟨39328378642, 208971104256⟩, 17,
    [⟨⟨3884284306, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨29099274868, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r33339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39328378642 208971104256 :=
  path (face J) hinv route11r33339 (by decide +kernel)

/-- Row (2,11), `t = 33351 + 177147z`: buyer `39342534418 + 208971104256z`. -/
def route11r33351 : Chain :=
  ⟨⟨39342534418, 208971104256⟩, 17,
    [⟨⟨14554874386, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3885682411, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨15542729650, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10361819764, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r33351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39342534418 208971104256 :=
  path (face J) hinv route11r33351 (by decide +kernel)

/-- Row (2,11), `t = 33410 + 177147z`: buyer `39412133650 + 208971104256z`. -/
def route11r33410 : Chain :=
  ⟨⟨39412133650, 208971104256⟩, 17,
    [⟨⟨27680401099, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1847443762, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨10935467092, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨32806401364, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨7290311410, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r33410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39412133650 208971104256 :=
  path (face J) hinv route11r33410 (by decide +kernel)

/-- Row (2,11), `t = 33414 + 177147z`: buyer `39416852242 + 208971104256z`. -/
def route11r33414 : Chain :=
  ⟨⟨39416852242, 208971104256⟩, 17,
    [⟨⟨36911620171, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨216279028, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨14582368468, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨31144179547, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r33414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39416852242 208971104256 :=
  path (face J) hinv route11r33414 (by decide +kernel)

/-- Row (2,11), `t = 33449 + 177147z`: buyer `39458139922 + 208971104256z`. -/
def route11r33449 : Chain :=
  ⟨⟨39458139922, 208971104256⟩, 17,
    [⟨⟨3288178324, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨14597642962, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r33449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39458139922 208971104256 :=
  path (face J) hinv route11r33449 (by decide +kernel)

/-- Row (2,11), `t = 33463 + 177147z`: buyer `39474654994 + 208971104256z`. -/
def route11r33463 : Chain :=
  ⟨⟨39474654994, 208971104256⟩, 17,
    [⟨⟨12321916372, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨27724314034, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨14603752756, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r33463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39474654994 208971104256 :=
  path (face J) hinv route11r33463 (by decide +kernel)

/-- Row (2,11), `t = 33535 + 177147z`: buyer `39559589650 + 208971104256z`. -/
def route11r33535 : Chain :=
  ⟨⟨39559589650, 208971104256⟩, 17,
    [⟨⟨2058071419, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14635174555, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r33535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39559589650 208971104256 :=
  path (face J) hinv route11r33535 (by decide +kernel)

/-- Row (2,11), `t = 33612 + 177147z`: buyer `39650422546 + 208971104256z`. -/
def route11r33612 : Chain :=
  ⟨⟨39650422546, 208971104256⟩, 17,
    [⟨⟨33455044018, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨29337556843, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8251187860, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨29337556852, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r33612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39650422546 208971104256 :=
  path (face J) hinv route11r33612 (by decide +kernel)

/-- Row (2,11), `t = 33676 + 177147z`: buyer `39725920018 + 208971104256z`. -/
def route11r33676 : Chain :=
  ⟨⟨39725920018, 208971104256⟩, 17,
    [⟨⟨20925587476, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨14696708914, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r33676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39725920018 208971104256 :=
  path (face J) hinv route11r33676 (by decide +kernel)

/-- Row (2,11), `t = 33801 + 177147z`: buyer `39873376018 + 208971104256z`. -/
def route11r33801 : Chain :=
  ⟨⟨39873376018, 208971104256⟩, 17,
    [⟨⟨29502521236, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨3687815026, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨37339128523, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r33801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39873376018 208971104256 :=
  path (face J) hinv route11r33801 (by decide +kernel)

/-- Row (2,11), `t = 33849 + 177147z`: buyer `39929999122 + 208971104256z`. -/
def route11r33849 : Chain :=
  ⟨⟨39929999122, 208971104256⟩, 17,
    [⟨⟨7386104251, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28044114580, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨6232025458, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨24928101874, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r33849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39929999122 208971104256 :=
  path (face J) hinv route11r33849 (by decide +kernel)

/-- Row (2,11), `t = 33855 + 177147z`: buyer `39937077010 + 208971104256z`. -/
def route11r33855 : Chain :=
  ⟨⟨39937077010, 208971104256⟩, 17,
    [⟨⟨7387413490, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22162240468, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨1972201330, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨29549654002, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r33855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39937077010 208971104256 :=
  path (face J) hinv route11r33855 (by decide +kernel)

/-- Row (2,11), `t = 33922 + 177147z`: buyer `40016113426 + 208971104256z`. -/
def route11r33922 : Chain :=
  ⟨⟨40016113426, 208971104256⟩, 17,
    [⟨⟨29608133419, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8327287531, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨28104595435, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r33922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40016113426 208971104256 :=
  path (face J) hinv route11r33922 (by decide +kernel)

/-- Row (2,11), `t = 33957 + 177147z`: buyer `40057401106 + 208971104256z`. -/
def route11r33957 : Chain :=
  ⟨⟨40057401106, 208971104256⟩, 17,
    [⟨⟨14819341204, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22229011828, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r33957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40057401106 208971104256 :=
  path (face J) hinv route11r33957 (by decide +kernel)

/-- Row (2,11), `t = 34135 + 177147z`: buyer `40267378450 + 208971104256z`. -/
def route11r34135 : Chain :=
  ⟨⟨40267378450, 208971104256⟩, 17,
    [⟨⟨10605400075, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨16759150804, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨29794045780, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r34135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40267378450 208971104256 :=
  path (face J) hinv route11r34135 (by decide +kernel)

/-- Row (2,11), `t = 34282 + 177147z`: buyer `40440786706 + 208971104256z`. -/
def route11r34282 : Chain :=
  ⟨⟨40440786706, 208971104256⟩, 17,
    [⟨⟨23964910642, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨18935237908, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨10651071538, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨14961175732, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r34282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40440786706 208971104256 :=
  path (face J) hinv route11r34282 (by decide +kernel)

/-- Row (2,11), `t = 34323 + 177147z`: buyer `40489152274 + 208971104256z`. -/
def route11r34323 : Chain :=
  ⟨⟨40489152274, 208971104256⟩, 17,
    [⟨⟨29958137362, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10663809652, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r34323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40489152274 208971104256 :=
  path (face J) hinv route11r34323 (by decide +kernel)

/-- Row (2,11), `t = 34400 + 177147z`: buyer `40579985170 + 208971104256z`. -/
def route11r34400 : Chain :=
  ⟨⟨40579985170, 208971104256⟩, 17,
    [⟨⟨18035548948, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨15012672571, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r34400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40579985170 208971104256 :=
  path (face J) hinv route11r34400 (by decide +kernel)

/-- Row (2,11), `t = 34495 + 177147z`: buyer `40692051730 + 208971104256z`. -/
def route11r34495 : Chain :=
  ⟨⟨40692051730, 208971104256⟩, 17,
    [⟨⟨10717248178, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨14289664267, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨1190805355, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15054131890, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r34495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40692051730 208971104256 :=
  path (face J) hinv route11r34495 (by decide +kernel)

/-- Row (2,11), `t = 34555 + 177147z`: buyer `40762830610 + 208971104256z`. -/
def route11r34555 : Chain :=
  ⟨⟨40762830610, 208971104256⟩, 17,
    [⟨⟨34393638322, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14314519387, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨15080316715, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨167748274, 859963392⟩, true, 17, 17⟩,
     ⟨⟨15080316724, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r34555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40762830610 208971104256 :=
  path (face J) hinv route11r34555 (by decide +kernel)

/-- Row (2,11), `t = 34582 + 177147z`: buyer `40794681106 + 208971104256z`. -/
def route11r34582 : Chain :=
  ⟨⟨40794681106, 208971104256⟩, 17,
    [⟨⟨34420512178, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨25467918571, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨7546049947, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16978612402, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨25467918580, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r34582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40794681106 208971104256 :=
  path (face J) hinv route11r34582 (by decide +kernel)

/-- Row (2,11), `t = 34629 + 177147z`: buyer `40850124562 + 208971104256z`. -/
def route11r34629 : Chain :=
  ⟨⟨40850124562, 208971104256⟩, 17,
    [⟨⟨19126898740, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨30225222802, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6375632914, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r34629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40850124562 208971104256 :=
  path (face J) hinv route11r34629 (by decide +kernel)

/-- Row (2,11), `t = 34681 + 177147z`: buyer `40911466258 + 208971104256z`. -/
def route11r34681 : Chain :=
  ⟨⟨40911466258, 208971104256⟩, 17,
    [⟨⟨12121915915, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨15135304852, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30270609748, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r34681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40911466258 208971104256 :=
  path (face J) hinv route11r34681 (by decide +kernel)

/-- Row (2,11), `t = 34756 + 177147z`: buyer `40999939858 + 208971104256z`. -/
def route11r34756 : Chain :=
  ⟨⟨40999939858, 208971104256⟩, 17,
    [⟨⟨21596676139, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨15168035476, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨30336071860, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨17064040402, 86973087744⟩, true, 30, 30⟩], 17⟩

theorem row11r34756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40999939858 208971104256 :=
  path (face J) hinv route11r34756 (by decide +kernel)

/-- Row (2,11), `t = 34809 + 177147z`: buyer `41062461202 + 208971104256z`. -/
def route11r34809 : Chain :=
  ⟨⟨41062461202, 208971104256⟩, 17,
    [⟨⟨19488629044, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨30382331698, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10814804596, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r34809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41062461202 208971104256 :=
  path (face J) hinv route11r34809 (by decide +kernel)

/-- Row (2,11), `t = 34819 + 177147z`: buyer `41074257682 + 208971104256z`. -/
def route11r34819 : Chain :=
  ⟨⟨41074257682, 208971104256⟩, 17,
    [⟨⟨32453734420, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨9615921364, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨30391059979, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r34819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41074257682 208971104256 :=
  path (face J) hinv route11r34819 (by decide +kernel)

/-- Row (2,11), `t = 34828 + 177147z`: buyer `41084874514 + 208971104256z`. -/
def route11r34828 : Chain :=
  ⟨⟨41084874514, 208971104256⟩, 17,
    [⟨⟨34665362866, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨3206135611, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨601150411, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2849898322, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨15199457716, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r34828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41084874514 208971104256 :=
  path (face J) hinv route11r34828 (by decide +kernel)

/-- Row (2,11), `t = 34833 + 177147z`: buyer `41090772754 + 208971104256z`. -/
def route11r34833 : Chain :=
  ⟨⟨41090772754, 208971104256⟩, 17,
    [⟨⟨30403279531, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4809893851, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨801648946, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨14429681515, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r34833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41090772754 208971104256 :=
  path (face J) hinv route11r34833 (by decide +kernel)

/-- Row (2,11), `t = 34858 + 177147z`: buyer `41120263954 + 208971104256z`. -/
def route11r34858 : Chain :=
  ⟨⟨41120263954, 208971104256⟩, 17,
    [⟨⟨7606275058, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2707507090, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨12183781906, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨21660056731, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r34858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41120263954 208971104256 :=
  path (face J) hinv route11r34858 (by decide +kernel)

/-- Row (2,11), `t = 34900 + 177147z`: buyer `41169809170 + 208971104256z`. -/
def route11r34900 : Chain :=
  ⟨⟨41169809170, 208971104256⟩, 17,
    [⟨⟨38553163723, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨15230879506, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15230879515, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r34900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41169809170 208971104256 :=
  path (face J) hinv route11r34900 (by decide +kernel)

/-- Row (2,11), `t = 34947 + 177147z`: buyer `41225252626 + 208971104256z`. -/
def route11r34947 : Chain :=
  ⟨⟨41225252626, 208971104256⟩, 17,
    [⟨⟨12214889650, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨22877086411, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨30502781938, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r34947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41225252626 208971104256 :=
  path (face J) hinv route11r34947 (by decide +kernel)

/-- Row (2,11), `t = 35138 + 177147z`: buyer `41450565394 + 208971104256z`. -/
def route11r35138 : Chain :=
  ⟨⟨41450565394, 208971104256⟩, 17,
    [⟨⟨3454213780, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨8625794635, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨30669492043, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r35138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41450565394 208971104256 :=
  path (face J) hinv route11r35138 (by decide +kernel)

/-- Row (2,11), `t = 35143 + 177147z`: buyer `41456463634 + 208971104256z`. -/
def route11r35143 : Chain :=
  ⟨⟨41456463634, 208971104256⟩, 17,
    [⟨⟨3639524923, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨23005392139, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1617566635, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1917116011, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r35143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41456463634 208971104256 :=
  path (face J) hinv route11r35143 (by decide +kernel)

/-- Row (2,11), `t = 35263 + 177147z`: buyer `41598021394 + 208971104256z`. -/
def route11r35263 : Chain :=
  ⟨⟨41598021394, 208971104256⟩, 17,
    [⟨⟨30778595515, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r35263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41598021394 208971104256 :=
  path (face J) hinv route11r35263 (by decide +kernel)

/-- Row (2,11), `t = 35314 + 177147z`: buyer `41658183442 + 208971104256z`. -/
def route11r35314 : Chain :=
  ⟨⟨41658183442, 208971104256⟩, 17,
    [⟨⟨23117332267, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨29257873714, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨15411554866, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r35314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41658183442 208971104256 :=
  path (face J) hinv route11r35314 (by decide +kernel)

/-- Row (2,11), `t = 35317 + 177147z`: buyer `41661722386 + 208971104256z`. -/
def route11r35317 : Chain :=
  ⟨⟨41661722386, 208971104256⟩, 17,
    [⟨⟨3853216018, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨11559648043, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨33866155, 169869312⟩, false, 21, 21⟩,
     ⟨⟨13004604091, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r35317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41661722386 208971104256 :=
  path (face J) hinv route11r35317 (by decide +kernel)

/-- Row (2,11), `t = 35374 + 177147z`: buyer `41728962322 + 208971104256z`. -/
def route11r35374 : Chain :=
  ⟨⟨41728962322, 208971104256⟩, 17,
    [⟨⟨5495171986, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1221149332, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15437739700, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r35374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41728962322 208971104256 :=
  path (face J) hinv route11r35374 (by decide +kernel)

/-- Row (2,11), `t = 35377 + 177147z`: buyer `41732501266 + 208971104256z`. -/
def route11r35377 : Chain :=
  ⟨⟨41732501266, 208971104256⟩, 17,
    [⟨⟨17368930036, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨34737860116, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨3663758683, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨15439048939, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r35377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41732501266 208971104256 :=
  path (face J) hinv route11r35377 (by decide +kernel)

/-- Row (2,11), `t = 35411 + 177147z`: buyer `41772609298 + 208971104256z`. -/
def route11r35411 : Chain :=
  ⟨⟨41772609298, 208971104256⟩, 17,
    [⟨⟨3481050772, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨15453886996, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30907774027, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r35411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41772609298 208971104256 :=
  path (face J) hinv route11r35411 (by decide +kernel)

/-- Row (2,11), `t = 35773 + 177147z`: buyer `42199641874 + 208971104256z`. -/
def route11r35773 : Chain :=
  ⟨⟨42199641874, 208971104256⟩, 17,
    [⟨⟨15611868820, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨31223737684, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r35773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42199641874 208971104256 :=
  path (face J) hinv route11r35773 (by decide +kernel)

/-- Row (2,11), `t = 35911 + 177147z`: buyer `42362433298 + 208971104256z`. -/
def route11r35911 : Chain :=
  ⟨⟨42362433298, 208971104256⟩, 17,
    [⟨⟨29752490836, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨309921778, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨31344187915, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r35911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42362433298 208971104256 :=
  path (face J) hinv route11r35911 (by decide +kernel)

/-- Row (2,11), `t = 35992 + 177147z`: buyer `42457984786 + 208971104256z`. -/
def route11r35992 : Chain :=
  ⟨⟨42457984786, 208971104256⟩, 17,
    [⟨⟨15707443483, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r35992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42457984786 208971104256 :=
  path (face J) hinv route11r35992 (by decide +kernel)

/-- Row (2,11), `t = 36115 + 177147z`: buyer `42603081490 + 208971104256z`. -/
def route11r36115 : Chain :=
  ⟨⟨42603081490, 208971104256⟩, 17,
    [⟨⟨19947670507, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1997019442, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨11220564628, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨394472971, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨31522244779, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r36115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42603081490 208971104256 :=
  path (face J) hinv route11r36115 (by decide +kernel)

/-- Row (2,11), `t = 36355 + 177147z`: buyer `42886197010 + 208971104256z`. -/
def route11r36355 : Chain :=
  ⟨⟨42886197010, 208971104256⟩, 17,
    [⟨⟨17849094418, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2010290482, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨40160462356, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨31731723451, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r36355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42886197010 208971104256 :=
  path (face J) hinv route11r36355 (by decide +kernel)

/-- Row (2,11), `t = 36358 + 177147z`: buyer `42889735954 + 208971104256z`. -/
def route11r36358 : Chain :=
  ⟨⟨42889735954, 208971104256⟩, 17,
    [⟨⟨33888186388, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨31734341938, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨185943412, 905969664⟩, true, 25, 25⟩,
     ⟨⟨7933585483, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r36358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42889735954 208971104256 :=
  path (face J) hinv route11r36358 (by decide +kernel)

/-- Row (2,11), `t = 36424 + 177147z`: buyer `42967592722 + 208971104256z`. -/
def route11r36424 : Chain :=
  ⟨⟨42967592722, 208971104256⟩, 17,
    [⟨⟨40236684850, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨15088756852, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7947987220, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3353057074, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨26824456603, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r36424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42967592722 208971104256 :=
  path (face J) hinv route11r36424 (by decide +kernel)

/-- Row (2,11), `t = 36457 + 177147z`: buyer `43006521106 + 208971104256z`. -/
def route11r36457 : Chain :=
  ⟨⟨43006521106, 208971104256⟩, 17,
    [⟨⟨20136569554, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨314633899, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨31820751883, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r36457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43006521106 208971104256 :=
  path (face J) hinv route11r36457 (by decide +kernel)

/-- Row (2,11), `t = 36546 + 177147z`: buyer `43111509778 + 208971104256z`. -/
def route11r36546 : Chain :=
  ⟨⟨43111509778, 208971104256⟩, 17,
    [⟨⟨23923825138, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨7569647794, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨31898433682, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨31898433556, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r36546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43111509778 208971104256 :=
  path (face J) hinv route11r36546 (by decide +kernel)

/-- Row (2,11), `t = 36592 + 177147z`: buyer `43165773586 + 208971104256z`. -/
def route11r36592 : Chain :=
  ⟨⟨43165773586, 208971104256⟩, 17,
    [⟨⟨36421121458, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨31938583627, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15969291787, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5988484468, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨35930906587, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r36592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43165773586 208971104256 :=
  path (face J) hinv route11r36592 (by decide +kernel)

/-- Row (2,11), `t = 36812 + 177147z`: buyer `43425296146 + 208971104256z`. -/
def route11r36812 : Chain :=
  ⟨⟨43425296146, 208971104256⟩, 17,
    [⟨⟨19300131604, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨8032651435, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨32130605746, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r36812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43425296146 208971104256 :=
  path (face J) hinv route11r36812 (by decide +kernel)

/-- Row (2,11), `t = 36842 + 177147z`: buyer `43460685586 + 208971104256z`. -/
def route11r36842 : Chain :=
  ⟨⟨43460685586, 208971104256⟩, 17,
    [⟨⟨15261914260, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9044097355, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨32156790580, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r36842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43460685586 208971104256 :=
  path (face J) hinv route11r36842 (by decide +kernel)

/-- Row (2,11), `t = 37015 + 177147z`: buyer `43664764690 + 208971104256z`. -/
def route11r37015 : Chain :=
  ⟨⟨43664764690, 208971104256⟩, 17,
    [⟨⟨36842145202, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨36346263499, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4038473611, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16153894891, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r37015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43664764690 208971104256 :=
  path (face J) hinv route11r37015 (by decide +kernel)

/-- Row (2,11), `t = 37234 + 177147z`: buyer `43923107602 + 208971104256z`. -/
def route11r37234 : Chain :=
  ⟨⟨43923107602, 208971104256⟩, 17,
    [⟨⟨4062367378, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨135565147, 644972544⟩, false, 15, 15⟩,
     ⟨⟨24374204299, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r37234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43923107602 208971104256 :=
  path (face J) hinv route11r37234 (by decide +kernel)

/-- Row (2,11), `t = 37596 + 177147z`: buyer `44350140178 + 208971104256z`. -/
def route11r37596 : Chain :=
  ⟨⟨44350140178, 208971104256⟩, 17,
    [⟨⟨3893565115, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4101862843, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨547532596, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨24611177044, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r37596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44350140178 208971104256 :=
  path (face J) hinv route11r37596 (by decide +kernel)

/-- Row (2,11), `t = 37924 + 177147z`: buyer `44737064722 + 208971104256z`. -/
def route11r37924 : Chain :=
  ⟨⟨44737064722, 208971104256⟩, 17,
    [⟨⟨35347804219, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨33101190235, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r37924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44737064722 208971104256 :=
  path (face J) hinv route11r37924 (by decide +kernel)

/-- Row (2,11), `t = 38003 + 177147z`: buyer `44830256914 + 208971104256z`. -/
def route11r38003 : Chain :=
  ⟨⟨44830256914, 208971104256⟩, 17,
    [⟨⟨3735854740, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨31485722356, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨6996827188, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨33170143636, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨15742861138, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r38003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44830256914 208971104256 :=
  path (face J) hinv route11r38003 (by decide +kernel)

/-- Row (2,11), `t = 38017 + 177147z`: buyer `44846771986 + 208971104256z`. -/
def route11r38017 : Chain :=
  ⟨⟨44846771986, 208971104256⟩, 17,
    [⟨⟨33182363179, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2952873874, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨13287932434, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨23622991003, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r38017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44846771986 208971104256 :=
  path (face J) hinv route11r38017 (by decide +kernel)

/-- Row (2,11), `t = 38072 + 177147z`: buyer `44911652626 + 208971104256z`. -/
def route11r38072 : Chain :=
  ⟨⟨44911652626, 208971104256⟩, 17,
    [⟨⟨39921469003, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨33230368747, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r38072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44911652626 208971104256 :=
  path (face J) hinv route11r38072 (by decide +kernel)

/-- Row (2,11), `t = 38121 + 177147z`: buyer `44969455378 + 208971104256z`. -/
def route11r38121 : Chain :=
  ⟨⟨44969455378, 208971104256⟩, 17,
    [⟨⟨16636568635, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16636568626, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4159142155, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨21055657204, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r38121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44969455378 208971104256 :=
  path (face J) hinv route11r38121 (by decide +kernel)

/-- Row (2,11), `t = 38131 + 177147z`: buyer `44981251858 + 208971104256z`. -/
def route11r38131 : Chain :=
  ⟨⟨44981251858, 208971104256⟩, 17,
    [⟨⟨37952931250, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨11846914066, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨18721048852, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨33281865586, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r38131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44981251858 208971104256 :=
  path (face J) hinv route11r38131 (by decide +kernel)

/-- Row (2,11), `t = 38161 + 177147z`: buyer `45016641298 + 208971104256z`. -/
def route11r38161 : Chain :=
  ⟨⟨45016641298, 208971104256⟩, 17,
    [⟨⟨8892176059, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨24981037012, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨2634718834, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨33308050420, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r38161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45016641298 208971104256 :=
  path (face J) hinv route11r38161 (by decide +kernel)

/-- Row (2,11), `t = 38271 + 177147z`: buyer `45146402578 + 208971104256z`. -/
def route11r38271 : Chain :=
  ⟨⟨45146402578, 208971104256⟩, 17,
    [⟨⟨7046169211, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2087753842, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨16702030738, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r38271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45146402578 208971104256 :=
  path (face J) hinv route11r38271 (by decide +kernel)

/-- Row (2,11), `t = 38503 + 177147z`: buyer `45420080914 + 208971104256z`. -/
def route11r38503 : Chain :=
  ⟨⟨45420080914, 208971104256⟩, 17,
    [⟨⟨16803278740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7088883220, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9451844299, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨23924980891, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r38503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45420080914 208971104256 :=
  path (face J) hinv route11r38503 (by decide +kernel)

/-- Row (2,11), `t = 38532 + 177147z`: buyer `45454290706 + 208971104256z`. -/
def route11r38532 : Chain :=
  ⟨⟨45454290706, 208971104256⟩, 17,
    [⟨⟨16815934747, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1182370411, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨10641333682, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨21282667435, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r38532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45454290706 208971104256 :=
  path (face J) hinv route11r38532 (by decide +kernel)

/-- Row (2,11), `t = 38544 + 177147z`: buyer `45468446482 + 208971104256z`. -/
def route11r38544 : Chain :=
  ⟨⟨45468446482, 208971104256⟩, 17,
    [⟨⟨2245355380, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨374225842, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨16426900, 75497472⟩, true, 23, 23⟩,
     ⟨⟨295684660, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨16821171730, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r38544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45468446482 208971104256 :=
  path (face J) hinv route11r38544 (by decide +kernel)

/-- Row (2,11), `t = 38572 + 177147z`: buyer `45501476626 + 208971104256z`. -/
def route11r38572 : Chain :=
  ⟨⟨45501476626, 208971104256⟩, 17,
    [⟨⟨35951783995, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨18937565227, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨33666782635, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r38572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45501476626 208971104256 :=
  path (face J) hinv route11r38572 (by decide +kernel)

/-- Row (2,11), `t = 38598 + 177147z`: buyer `45532147474 + 208971104256z`. -/
def route11r38598 : Chain :=
  ⟨⟨45532147474, 208971104256⟩, 17,
    [⟨⟨23984011819, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨16844738068, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨394798546, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨31978682452, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨35976017755, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r38598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45532147474 208971104256 :=
  path (face J) hinv route11r38598 (by decide +kernel)

/-- Row (2,11), `t = 38653 + 177147z`: buyer `45597028114 + 208971104256z`. -/
def route11r38653 : Chain :=
  ⟨⟨45597028114, 208971104256⟩, 17,
    [⟨⟨18977333428, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16868740843, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r38653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45597028114 208971104256 :=
  path (face J) hinv route11r38653 (by decide +kernel)

/-- Row (2,11), `t = 38692 + 177147z`: buyer `45643034386 + 208971104256z`. -/
def route11r38692 : Chain :=
  ⟨⟨45643034386, 208971104256⟩, 17,
    [⟨⟨12664320724, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2110720123, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r38692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45643034386 208971104256 :=
  path (face J) hinv route11r38692 (by decide +kernel)

/-- Row (2,11), `t = 38700 + 177147z`: buyer `45652471570 + 208971104256z`. -/
def route11r38700 : Chain :=
  ⟨⟨45652471570, 208971104256⟩, 17,
    [⟨⟨12666939211, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨16889252347, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33778504594, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r38700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45652471570 208971104256 :=
  path (face J) hinv route11r38700 (by decide +kernel)

/-- Row (2,11), `t = 38707 + 177147z`: buyer `45660729106 + 208971104256z`. -/
def route11r38707 : Chain :=
  ⟨⟨45660729106, 208971104256⟩, 17,
    [⟨⟨6012935515, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨12669230386, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨4750961275, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨33784614388, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r38707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45660729106 208971104256 :=
  path (face J) hinv route11r38707 (by decide +kernel)

/-- Row (2,11), `t = 38778 + 177147z`: buyer `45744484114 + 208971104256z`. -/
def route11r38778 : Chain :=
  ⟨⟨45744484114, 208971104256⟩, 17,
    [⟨⟨25384938868, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨19038704212, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨8461646290, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r38778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45744484114 208971104256 :=
  path (face J) hinv route11r38778 (by decide +kernel)

/-- Row (2,11), `t = 38788 + 177147z`: buyer `45756280594 + 208971104256z`. -/
def route11r38788 : Chain :=
  ⟨⟨45756280594, 208971104256⟩, 17,
    [⟨⟨4017012283, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨33855313330, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨8463828331, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨16927656715, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r38788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45756280594 208971104256 :=
  path (face J) hinv route11r38788 (by decide +kernel)

/-- Row (2,11), `t = 38950 + 177147z`: buyer `45947383570 + 208971104256z`. -/
def route11r38950 : Chain :=
  ⟨⟨45947383570, 208971104256⟩, 17,
    [⟨⟨8499177874, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1344596500, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨33996711538, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨8499177883, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r38950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45947383570 208971104256 :=
  path (face J) hinv route11r38950 (by decide +kernel)

/-- Row (2,11), `t = 38980 + 177147z`: buyer `45982773010 + 208971104256z`. -/
def route11r38980 : Chain :=
  ⟨⟨45982773010, 208971104256⟩, 17,
    [⟨⟨27249050674, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨28706818987, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨34022896372, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r38980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45982773010 208971104256 :=
  path (face J) hinv route11r38980 (by decide +kernel)

/-- Row (2,11), `t = 39084 + 177147z`: buyer `46105456402 + 208971104256z`. -/
def route11r39084 : Chain :=
  ⟨⟨46105456402, 208971104256⟩, 17,
    [⟨⟨38901478834, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨8095333906, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨17056835227, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36429002587, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r39084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46105456402 208971104256 :=
  path (face J) hinv route11r39084 (by decide +kernel)

/-- Row (2,11), `t = 39130 + 177147z`: buyer `46159720210 + 208971104256z`. -/
def route11r39130 : Chain :=
  ⟨⟨46159720210, 208971104256⟩, 17,
    [⟨⟨24314585131, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨17076910267, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r39130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46159720210 208971104256 :=
  path (face J) hinv route11r39130 (by decide +kernel)

/-- Row (2,11), `t = 39282 + 177147z`: buyer `46339026706 + 208971104256z`. -/
def route11r39282 : Chain :=
  ⟨⟨46339026706, 208971104256⟩, 17,
    [⟨⟨17143245163, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2288346994, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨25714867771, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r39282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46339026706 208971104256 :=
  path (face J) hinv route11r39282 (by decide +kernel)

/-- Row (2,11), `t = 39324 + 177147z`: buyer `46388571922 + 208971104256z`. -/
def route11r39324 : Chain :=
  ⟨⟨46388571922, 208971104256⟩, 17,
    [⟨⟨25742361844, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨7240039282, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨21720117835, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨16290088363, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨8580787282, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r39324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46388571922 208971104256 :=
  path (face J) hinv route11r39324 (by decide +kernel)

/-- Row (2,11), `t = 39679 + 177147z`: buyer `46807346962 + 208971104256z`. -/
def route11r39679 : Chain :=
  ⟨⟨46807346962, 208971104256⟩, 17,
    [⟨⟨39493698994, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨17316501490, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r39679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46807346962 208971104256 :=
  path (face J) hinv route11r39679 (by decide +kernel)

/-- Row (2,11), `t = 39745 + 177147z`: buyer `46885203730 + 208971104256z`. -/
def route11r39745 : Chain :=
  ⟨⟨46885203730, 208971104256⟩, 17,
    [⟨⟨39026935828, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨13008978388, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨17345304811, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r39745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46885203730 208971104256 :=
  path (face J) hinv route11r39745 (by decide +kernel)

/-- Row (2,11), `t = 39768 + 177147z`: buyer `46912335634 + 208971104256z`. -/
def route11r39768 : Chain :=
  ⟨⟨46912335634, 208971104256⟩, 17,
    [⟨⟨43930710235, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨17355342331, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r39768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46912335634 208971104256 :=
  path (face J) hinv route11r39768 (by decide +kernel)

/-- Row (2,11), `t = 40041 + 177147z`: buyer `47234379538 + 208971104256z`. -/
def route11r40041 : Chain :=
  ⟨⟨47234379538, 208971104256⟩, 17,
    [⟨⟨16587107218, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨17474483323, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r40041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47234379538 208971104256 :=
  path (face J) hinv route11r40041 (by decide +kernel)

/-- Row (2,11), `t = 40042 + 177147z`: buyer `47235559186 + 208971104256z`. -/
def route11r40042 : Chain :=
  ⟨⟨47235559186, 208971104256⟩, 17,
    [⟨⟨4914821170, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨8737459867, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r40042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47235559186 208971104256 :=
  path (face J) hinv route11r40042 (by decide +kernel)

/-- Row (2,11), `t = 40112 + 177147z`: buyer `47318134546 + 208971104256z`. -/
def route11r40112 : Chain :=
  ⟨⟨47318134546, 208971104256⟩, 17,
    [⟨⟨3943177876, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨35010937522, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3692559826, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨10515141010, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r40112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47318134546 208971104256 :=
  path (face J) hinv route11r40112 (by decide +kernel)

/-- Row (2,11), `t = 40291 + 177147z`: buyer `47529291538 + 208971104256z`. -/
def route11r40291 : Chain :=
  ⟨⟨47529291538, 208971104256⟩, 17,
    [⟨⟨39563070292, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨35167174516, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3709037746, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨17583586795, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r40291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47529291538 208971104256 :=
  path (face J) hinv route11r40291 (by decide +kernel)

/-- Row (2,11), `t = 40310 + 177147z`: buyer `47551704850 + 208971104256z`. -/
def route11r40310 : Chain :=
  ⟨⟨47551704850, 208971104256⟩, 17,
    [⟨⟨3962642068, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨35183757268, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨17591878603, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10567045522, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r40310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47551704850 208971104256 :=
  path (face J) hinv route11r40310 (by decide +kernel)

/-- Row (2,11), `t = 40382 + 177147z`: buyer `47636639506 + 208971104256z`. -/
def route11r40382 : Chain :=
  ⟨⟨47636639506, 208971104256⟩, 17,
    [⟨⟨39652426036, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨17623300402, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10585919890, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r40382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47636639506 208971104256 :=
  path (face J) hinv route11r40382 (by decide +kernel)

/-- Row (2,11), `t = 40391 + 177147z`: buyer `47647256338 + 208971104256z`. -/
def route11r40391 : Chain :=
  ⟨⟨47647256338, 208971104256⟩, 17,
    [⟨⟨3970604692, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨1323534898, 5804752896⟩, false, 15, 15⟩,
     ⟨⟨35254456363, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10588279186, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r40391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47647256338 208971104256 :=
  path (face J) hinv route11r40391 (by decide +kernel)

/-- Row (2,11), `t = 40503 + 177147z`: buyer `47779376914 + 208971104256z`. -/
def route11r40503 : Chain :=
  ⟨⟨47779376914, 208971104256⟩, 17,
    [⟨⟨22676540212, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨35352213076, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨621425620, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨11185661170, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r40503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47779376914 208971104256 :=
  path (face J) hinv route11r40503 (by decide +kernel)

/-- Row (2,11), `t = 40506 + 177147z`: buyer `47782915858 + 208971104256z`. -/
def route11r40506 : Chain :=
  ⟨⟨47782915858, 208971104256⟩, 17,
    [⟨⟨22678219828, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨12584800882, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨8838707860, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨35354831563, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r40506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47782915858 208971104256 :=
  path (face J) hinv route11r40506 (by decide +kernel)

/-- Row (2,11), `t = 40564 + 177147z`: buyer `47851335442 + 208971104256z`. -/
def route11r40564 : Chain :=
  ⟨⟨47851335442, 208971104256⟩, 17,
    [⟨⟨40374564274, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6301410427, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨17702727787, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r40564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47851335442 208971104256 :=
  path (face J) hinv route11r40564 (by decide +kernel)

/-- Row (2,11), `t = 40588 + 177147z`: buyer `47879646994 + 208971104256z`. -/
def route11r40588 : Chain :=
  ⟨⟨47879646994, 208971104256⟩, 17,
    [⟨⟨8856600850, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨35426403442, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r40588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47879646994 208971104256 :=
  path (face J) hinv route11r40588 (by decide +kernel)

/-- Row (2,11), `t = 40722 + 177147z`: buyer `48037719826 + 208971104256z`. -/
def route11r40722 : Chain :=
  ⟨⟨48037719826, 208971104256⟩, 17,
    [⟨⟨22799152180, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨17771681179, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22492283995, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r40722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48037719826 208971104256 :=
  path (face J) hinv route11r40722 (by decide +kernel)

/-- Row (2,11), `t = 40796 + 177147z`: buyer `48125013778 + 208971104256z`. -/
def route11r40796 : Chain :=
  ⟨⟨48125013778, 208971104256⟩, 17,
    [⟨⟨4010417812, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨35607951730, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨15022104724, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2816644564, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨12674900539, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10694447506, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r40796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48125013778 208971104256 :=
  path (face J) hinv route11r40796 (by decide +kernel)

/-- Row (2,11), `t = 40927 + 177147z`: buyer `48279547666 + 208971104256z`. -/
def route11r40927 : Chain :=
  ⟨⟨48279547666, 208971104256⟩, 17,
    [⟨⟨9536700763, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨22605512923, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨17861146066, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2232643186, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨35722292059, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r40927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48279547666 208971104256 :=
  path (face J) hinv route11r40927 (by decide +kernel)

/-- Row (2,11), `t = 41110 + 177147z`: buyer `48495423250 + 208971104256z`. -/
def route11r41110 : Chain :=
  ⟨⟨48495423250, 208971104256⟩, 17,
    [⟨⟨40367271988, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨6727878667, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨26911514683, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨17941009771, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r41110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48495423250 208971104256 :=
  path (face J) hinv route11r41110 (by decide +kernel)

/-- Row (2,11), `t = 41245 + 177147z`: buyer `48654675730 + 208971104256z`. -/
def route11r41245 : Chain :=
  ⟨⟨48654675730, 208971104256⟩, 17,
    [⟨⟨17085866923, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨35999851483, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17999925643, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r41245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48654675730 208971104256 :=
  path (face J) hinv route11r41245 (by decide +kernel)

/-- Row (2,11), `t = 41263 + 177147z`: buyer `48675909394 + 208971104256z`. -/
def route11r41263 : Chain :=
  ⟨⟨48675909394, 208971104256⟩, 17,
    [⟨⟨20258753716, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6752917963, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9003890548, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r41263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48675909394 208971104256 :=
  path (face J) hinv route11r41263 (by decide +kernel)

/-- Row (2,11), `t = 41508 + 177147z`: buyer `48964923154 + 208971104256z`. -/
def route11r41508 : Chain :=
  ⟨⟨48964923154, 208971104256⟩, 17,
    [⟨⟨14508125362, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2295230770, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨30568560427, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨9057351250, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r41508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48964923154 208971104256 :=
  path (face J) hinv route11r41508 (by decide +kernel)

/-- Row (2,11), `t = 41515 + 177147z`: buyer `48973180690 + 208971104256z`. -/
def route11r41515 : Chain :=
  ⟨⟨48973180690, 208971104256⟩, 17,
    [⟨⟨15286857787, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨5732571691, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨11465143435, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨18117757396, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r41515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48973180690 208971104256 :=
  path (face J) hinv route11r41515 (by decide +kernel)

/-- Row (2,11), `t = 41536 + 177147z`: buyer `48997953298 + 208971104256z`. -/
def route11r41536 : Chain :=
  ⟨⟨48997953298, 208971104256⟩, 17,
    [⟨⟨41342023090, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6452405371, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨27190382482, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨119488987, 509607936⟩, true, 21, 21⟩,
     ⟨⟨9063461044, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r41536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48997953298 208971104256 :=
  path (face J) hinv route11r41536 (by decide +kernel)

/-- Row (2,11), `t = 41641 + 177147z`: buyer `49121816338 + 208971104256z`. -/
def route11r41641 : Chain :=
  ⟨⟨49121816338, 208971104256⟩, 17,
    [⟨⟨30666508075, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨36345491092, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r41641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49121816338 208971104256 :=
  path (face J) hinv route11r41641 (by decide +kernel)

/-- Row (2,11), `t = 41656 + 177147z`: buyer `49139511058 + 208971104256z`. -/
def route11r41656 : Chain :=
  ⟨⟨49139511058, 208971104256⟩, 17,
    [⟨⟨23322072628, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨40903406443, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨11504083060, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨18179291755, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r41656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49139511058 208971104256 :=
  path (face J) hinv route11r41656 (by decide +kernel)

/-- Row (2,11), `t = 41716 + 177147z`: buyer `49210289938 + 208971104256z`. -/
def route11r41716 : Chain :=
  ⟨⟨49210289938, 208971104256⟩, 17,
    [⟨⟨18205476562, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨284460571, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨40962322324, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r41716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49210289938 208971104256 :=
  path (face J) hinv route11r41716 (by decide +kernel)

/-- Row (2,11), `t = 41800 + 177147z`: buyer `49309380370 + 208971104256z`. -/
def route11r41800 : Chain :=
  ⟨⟨49309380370, 208971104256⟩, 17,
    [⟨⟨41604789682, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨30783603403, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨9121067668, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30783603412, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r41800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49309380370 208971104256 :=
  path (face J) hinv route11r41800 (by decide +kernel)

/-- Row (2,11), `t = 41848 + 177147z`: buyer `49366003474 + 208971104256z`. -/
def route11r41848 : Chain :=
  ⟨⟨49366003474, 208971104256⟩, 17,
    [⟨⟨36526166443, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r41848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49366003474 208971104256 :=
  path (face J) hinv route11r41848 (by decide +kernel)

/-- Row (2,11), `t = 41883 + 177147z`: buyer `49407291154 + 208971104256z`. -/
def route11r41883 : Chain :=
  ⟨⟨49407291154, 208971104256⟩, 17,
    [⟨⟨26025239755, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2168769979, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨18278357707, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r41883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49407291154 208971104256 :=
  path (face J) hinv route11r41883 (by decide +kernel)

/-- Row (2,11), `t = 42045 + 177147z`: buyer `49598394130 + 208971104256z`. -/
def route11r42045 : Chain :=
  ⟨⟨49598394130, 208971104256⟩, 17,
    [⟨⟨5805756235, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨483813019, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨9174528379, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r42045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49598394130 208971104256 :=
  path (face J) hinv route11r42045 (by decide +kernel)

/-- Row (2,11), `t = 42082 + 177147z`: buyer `49642041106 + 208971104256z`. -/
def route11r42082 : Chain :=
  ⟨⟨49642041106, 208971104256⟩, 17,
    [⟨⟨34865192107, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨408576466, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨13773902932, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨9182602036, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r42082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49642041106 208971104256 :=
  path (face J) hinv route11r42082 (by decide +kernel)

/-- Row (2,11), `t = 42121 + 177147z`: buyer `49688047378 + 208971104256z`. -/
def route11r42121 : Chain :=
  ⟨⟨49688047378, 208971104256⟩, 17,
    [⟨⟨41924289970, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨20680002235, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨31020003442, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨8724376018, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨36764448427, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r42121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49688047378 208971104256 :=
  path (face J) hinv route11r42121 (by decide +kernel)

/-- Row (2,11), `t = 42148 + 177147z`: buyer `49719897874 + 208971104256z`. -/
def route11r42148 : Chain :=
  ⟨⟨49719897874, 208971104256⟩, 17,
    [⟨⟨4598501842, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3273738130, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨14731821586, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨26189905051, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r42148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49719897874 208971104256 :=
  path (face J) hinv route11r42148 (by decide +kernel)

/-- Row (2,11), `t = 42225 + 177147z`: buyer `49810730770 + 208971104256z`. -/
def route11r42225 : Chain :=
  ⟨⟨49810730770, 208971104256⟩, 17,
    [⟨⟨4606902811, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18427611250, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18427611259, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r42225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49810730770 208971104256 :=
  path (face J) hinv route11r42225 (by decide +kernel)

/-- Row (2,11), `t = 42334 + 177147z`: buyer `49939312402 + 208971104256z`. -/
def route11r42334 : Chain :=
  ⟨⟨49939312402, 208971104256⟩, 17,
    [⟨⟨46765300267, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨18475180363, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18475180372, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r42334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49939312402 208971104256 :=
  path (face J) hinv route11r42334 (by decide +kernel)

/-- Row (2,11), `t = 42337 + 177147z`: buyer `49942851346 + 208971104256z`. -/
def route11r42337 : Chain :=
  ⟨⟨49942851346, 208971104256⟩, 17,
    [⟨⟨13857367195, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨17538230386, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18476489611, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r42337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49942851346 208971104256 :=
  path (face J) hinv route11r42337 (by decide +kernel)

/-- Row (2,11), `t = 42387 + 177147z`: buyer `50001833746 + 208971104256z`. -/
def route11r42387 : Chain :=
  ⟨⟨50001833746, 208971104256⟩, 17,
    [⟨⟨11705961979, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2343835954, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨11705961970, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9249155092, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨41621198194, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r42387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50001833746 208971104256 :=
  path (face J) hinv route11r42387 (by decide +kernel)

/-- Row (2,11), `t = 42394 + 177147z`: buyer `50010091282 + 208971104256z`. -/
def route11r42394 : Chain :=
  ⟨⟨50010091282, 208971104256⟩, 17,
    [⟨⟨42196014514, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨4625341300, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1734502987, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨37002730411, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r42394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50010091282 208971104256 :=
  path (face J) hinv route11r42394 (by decide +kernel)

/-- Row (2,11), `t = 42495 + 177147z`: buyer `50129235730 + 208971104256z`. -/
def route11r42495 : Chain :=
  ⟨⟨50129235730, 208971104256⟩, 17,
    [⟨⟨18545442994, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23471576308, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r42495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50129235730 208971104256 :=
  path (face J) hinv route11r42495 (by decide +kernel)

/-- Row (2,11), `t = 42519 + 177147z`: buyer `50157547282 + 208971104256z`. -/
def route11r42519 : Chain :=
  ⟨⟨50157547282, 208971104256⟩, 17,
    [⟨⟨23484832363, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨37111833883, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r42519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50157547282 208971104256 :=
  path (face J) hinv route11r42519 (by decide +kernel)

/-- Row (2,11), `t = 42607 + 177147z`: buyer `50261356306 + 208971104256z`. -/
def route11r42607 : Chain :=
  ⟨⟨50261356306, 208971104256⟩, 17,
    [⟨⟨13945741003, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨2356001074, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨10459305739, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨18594321364, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r42607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50261356306 208971104256 :=
  path (face J) hinv route11r42607 (by decide +kernel)

/-- Row (2,11), `t = 42628 + 177147z`: buyer `50286128914 + 208971104256z`. -/
def route11r42628 : Chain :=
  ⟨⟨50286128914, 208971104256⟩, 17,
    [⟨⟨41857843627, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1162717867, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4650871474, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9301743028, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r42628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50286128914 208971104256 :=
  path (face J) hinv route11r42628 (by decide +kernel)

/-- Row (2,11), `t = 42702 + 177147z`: buyer `50373422866 + 208971104256z`. -/
def route11r42702 : Chain :=
  ⟨⟨50373422866, 208971104256⟩, 17,
    [⟨⟨13976835499, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨9950305780, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨18635780683, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r42702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50373422866 208971104256 :=
  path (face J) hinv route11r42702 (by decide +kernel)

/-- Row (2,11), `t = 42717 + 177147z`: buyer `50391117586 + 208971104256z`. -/
def route11r42717 : Chain :=
  ⟨⟨50391117586, 208971104256⟩, 17,
    [⟨⟨42517505458, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨9321163444, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14930701588, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨3495436219, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨41945235508, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r42717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50391117586 208971104256 :=
  path (face J) hinv route11r42717 (by decide +kernel)

/-- Row (2,11), `t = 42725 + 177147z`: buyer `50400554770 + 208971104256z`. -/
def route11r42725 : Chain :=
  ⟨⟨50400554770, 208971104256⟩, 17,
    [⟨⟨4200046228, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨18645818203, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r42725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50400554770 208971104256 :=
  path (face J) hinv route11r42725 (by decide +kernel)

/-- Row (2,11), `t = 42756 + 177147z`: buyer `50437123858 + 208971104256z`. -/
def route11r42756 : Chain :=
  ⟨⟨50437123858, 208971104256⟩, 17,
    [⟨⟨2490722164, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨20991765682, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨37318694068, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r42756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50437123858 208971104256 :=
  path (face J) hinv route11r42756 (by decide +kernel)

/-- Row (2,11), `t = 42877 + 177147z`: buyer `50579861266 + 208971104256z`. -/
def route11r42877 : Chain :=
  ⟨⟨50579861266, 208971104256⟩, 17,
    [⟨⟨18712153099, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7017057460, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨18712153108, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨26642889883, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r42877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50579861266 208971104256 :=
  path (face J) hinv route11r42877 (by decide +kernel)

/-- Row (2,11), `t = 42919 + 177147z`: buyer `50629406482 + 208971104256z`. -/
def route11r42919 : Chain :=
  ⟨⟨50629406482, 208971104256⟩, 17,
    [⟨⟨40003481620, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨5267948203, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨54874459, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1170655156, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r42919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50629406482 208971104256 :=
  path (face J) hinv route11r42919 (by decide +kernel)

/-- Row (2,11), `t = 43302 + 177147z`: buyer `51081211666 + 208971104256z`. -/
def route11r43302 : Chain :=
  ⟨⟨51081211666, 208971104256⟩, 17,
    [⟨⟨5045057938, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨37795258036, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r43302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51081211666 208971104256 :=
  path (face J) hinv route11r43302 (by decide +kernel)

/-- Row (2,11), `t = 43377 + 177147z`: buyer `51169685266 + 208971104256z`. -/
def route11r43377 : Chain :=
  ⟨⟨51169685266, 208971104256⟩, 17,
    [⟨⟨18930360043, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7098885019, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨40430368603, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r43377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51169685266 208971104256 :=
  path (face J) hinv route11r43377 (by decide +kernel)

/-- Row (2,11), `t = 43450 + 177147z`: buyer `51255799570 + 208971104256z`. -/
def route11r43450 : Chain :=
  ⟨⟨51255799570, 208971104256⟩, 17,
    [⟨⟨43247080882, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨37924436539, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨37924436980, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨15999371668, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r43450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51255799570 208971104256 :=
  path (face J) hinv route11r43450 (by decide +kernel)

/-- Row (2,11), `t = 43582 + 177147z`: buyer `51411513106 + 208971104256z`. -/
def route11r43582 : Chain :=
  ⟨⟨51411513106, 208971104256⟩, 17,
    [⟨⟨9509912443, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4011994315, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨48143931796, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r43582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51411513106 208971104256 :=
  path (face J) hinv route11r43582 (by decide +kernel)

/-- Row (2,11), `t = 43611 + 177147z`: buyer `51445722898 + 208971104256z`. -/
def route11r43611 : Chain :=
  ⟨⟨51445722898, 208971104256⟩, 17,
    [⟨⟨38064961819, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r43611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51445722898 208971104256 :=
  path (face J) hinv route11r43611 (by decide +kernel)

/-- Row (2,11), `t = 43912 + 177147z`: buyer `51800796946 + 208971104256z`. -/
def route11r43912 : Chain :=
  ⟨⟨51800796946, 208971104256⟩, 17,
    [⟨⟨10232256187, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨8084745586, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨32338982548, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨19163841490, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r43912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51800796946 208971104256 :=
  path (face J) hinv route11r43912 (by decide +kernel)

/-- Row (2,11), `t = 43972 + 177147z`: buyer `51871575826 + 208971104256z`. -/
def route11r43972 : Chain :=
  ⟨⟨51871575826, 208971104256⟩, 17,
    [⟨⟨3035922130, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3035922139, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨1138470868, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨19190026324, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r43972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51871575826 208971104256 :=
  path (face J) hinv route11r43972 (by decide +kernel)

/-- Row (2,11), `t = 43999 + 177147z`: buyer `51903426322 + 208971104256z`. -/
def route11r43999 : Chain :=
  ⟨⟨51903426322, 208971104256⟩, 17,
    [⟨⟨41010114619, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨36453435220, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨7200678484, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨38403618994, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4050381691, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r43999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51903426322 208971104256 :=
  path (face J) hinv route11r43999 (by decide +kernel)

/-- Row (2,11), `t = 44098 + 177147z`: buyer `52020211474 + 208971104256z`. -/
def route11r44098 : Chain :=
  ⟨⟨52020211474, 208971104256⟩, 17,
    [⟨⟨16237980946, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10825320628, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨38490028948, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r44098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52020211474 208971104256 :=
  path (face J) hinv route11r44098 (by decide +kernel)

/-- Row (2,11), `t = 44173 + 177147z`: buyer `52108685074 + 208971104256z`. -/
def route11r44173 : Chain :=
  ⟨⟨52108685074, 208971104256⟩, 17,
    [⟨⟨19277745499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1715512267, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨43374927412, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r44173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52108685074 208971104256 :=
  path (face J) hinv route11r44173 (by decide +kernel)

/-- Row (2,11), `t = 44183 + 177147z`: buyer `52120481554 + 208971104256z`. -/
def route11r44183 : Chain :=
  ⟨⟨52120481554, 208971104256⟩, 17,
    [⟨⟨23164658452, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨8134640011, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9641054827, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r44183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52120481554 208971104256 :=
  path (face J) hinv route11r44183 (by decide +kernel)

/-- Row (2,11), `t = 44286 + 177147z`: buyer `52241985298 + 208971104256z`. -/
def route11r44286 : Chain :=
  ⟨⟨52241985298, 208971104256⟩, 17,
    [⟨⟨38654120539, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨24460810642, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13759206004, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r44286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52241985298 208971104256 :=
  path (face J) hinv route11r44286 (by decide +kernel)

/-- Row (2,11), `t = 44443 + 177147z`: buyer `52427190034 + 208971104256z`. -/
def route11r44443 : Chain :=
  ⟨⟨52427190034, 208971104256⟩, 17,
    [⟨⟨19395577243, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2424447154, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10910012212, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r44443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52427190034 208971104256 :=
  path (face J) hinv route11r44443 (by decide +kernel)

/-- Row (2,11), `t = 44910 + 177147z`: buyer `52978085650 + 208971104256z`. -/
def route11r44910 : Chain :=
  ⟨⟨52978085650, 208971104256⟩, 17,
    [⟨⟨15697210546, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2483347762, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨29399073778, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨19599382612, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨39198765106, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r44910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52978085650 208971104256 :=
  path (face J) hinv route11r44910 (by decide +kernel)

/-- Row (2,11), `t = 44961 + 177147z`: buyer `53038247698 + 208971104256z`. -/
def route11r44961 : Chain :=
  ⟨⟨53038247698, 208971104256⟩, 17,
    [⟨⟨29432459467, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨4905409906, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4905409915, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r44961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53038247698 208971104256 :=
  path (face J) hinv route11r44961 (by decide +kernel)

/-- Row (2,11), `t = 45064 + 177147z`: buyer `53159751442 + 208971104256z`. -/
def route11r45064 : Chain :=
  ⟨⟨53159751442, 208971104256⟩, 17,
    [⟨⟨19666590292, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39333180628, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨3500230546, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨15751037458, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨28001844379, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r45064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53159751442 208971104256 :=
  path (face J) hinv route11r45064 (by decide +kernel)

/-- Row (2,11), `t = 45078 + 177147z`: buyer `53176266514 + 208971104256z`. -/
def route11r45078 : Chain :=
  ⟨⟨53176266514, 208971104256⟩, 17,
    [⟨⟨44263575154, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨984745675, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨19672700050, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6224565259, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨42015815515, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r45078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53176266514 208971104256 :=
  path (face J) hinv route11r45078 (by decide +kernel)

/-- Row (2,11), `t = 45321 + 177147z`: buyer `53462920978 + 208971104256z`. -/
def route11r45321 : Chain :=
  ⟨⟨53462920978, 208971104256⟩, 17,
    [⟨⟨9889374322, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25032478834, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨9889374331, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨42242307931, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r45321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53462920978 208971104256 :=
  path (face J) hinv route11r45321 (by decide +kernel)

/-- Row (2,11), `t = 45413 + 177147z`: buyer `53571448594 + 208971104256z`. -/
def route11r45413 : Chain :=
  ⟨⟨53571448594, 208971104256⟩, 17,
    [⟨⟨5574065266, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨9909449371, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8361097876, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨11904766354, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r45413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53571448594 208971104256 :=
  path (face J) hinv route11r45413 (by decide +kernel)

/-- Row (2,11), `t = 45430 + 177147z`: buyer `53591502610 + 208971104256z`. -/
def route11r45430 : Chain :=
  ⟨⟨53591502610, 208971104256⟩, 17,
    [⟨⟨14869738315, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨19826317810, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3717434539, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨39652635547, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r45430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53591502610 208971104256 :=
  path (face J) hinv route11r45430 (by decide +kernel)

/-- Row (2,11), `t = 45433 + 177147z`: buyer `53595041554 + 208971104256z`. -/
def route11r45433 : Chain :=
  ⟨⟨53595041554, 208971104256⟩, 17,
    [⟨⟨31760024626, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨3136792555, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨39655254034, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r45433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53595041554 208971104256 :=
  path (face J) hinv route11r45433 (by decide +kernel)

/-- Row (2,11), `t = 45550 + 177147z`: buyer `53733060370 + 208971104256z`. -/
def route11r45550 : Chain :=
  ⟨⟨53733060370, 208971104256⟩, 17,
    [⟨⟨18869222827, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨442247410, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨19878687442, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r45550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53733060370 208971104256 :=
  path (face J) hinv route11r45550 (by decide +kernel)

/-- Row (2,11), `t = 45682 + 177147z`: buyer `53888773906 + 208971104256z`. -/
def route11r45682 : Chain :=
  ⟨⟨53888773906, 208971104256⟩, 17,
    [⟨⟨44856661618, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨15967044091, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨33642496171, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨19936294075, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r45682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53888773906 208971104256 :=
  path (face J) hinv route11r45682 (by decide +kernel)

/-- Row (2,11), `t = 45713 + 177147z`: buyer `53925342994 + 208971104256z`. -/
def route11r45713 : Chain :=
  ⟨⟨53925342994, 208971104256⟩, 17,
    [⟨⟨14962367179, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨14962367188, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨39899645812, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r45713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53925342994 208971104256 :=
  path (face J) hinv route11r45713 (by decide +kernel)

/-- Row (2,11), `t = 45768 + 177147z`: buyer `53990223634 + 208971104256z`. -/
def route11r45768 : Chain :=
  ⟨⟨53990223634, 208971104256⟩, 17,
    [⟨⟨19973825650, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6319843291, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨7490184562, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨18959529835, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r45768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53990223634 208971104256 :=
  path (face J) hinv route11r45768 (by decide +kernel)

/-- Row (2,11), `t = 45874 + 177147z`: buyer `54115266322 + 208971104256z`. -/
def route11r45874 : Chain :=
  ⟨⟨54115266322, 208971104256⟩, 17,
    [⟨⟨16891947163, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨2111493394, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1781572555, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨40040171083, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r45874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54115266322 208971104256 :=
  path (face J) hinv route11r45874 (by decide +kernel)

/-- Row (2,11), `t = 45888 + 177147z`: buyer `54131781394 + 208971104256z`. -/
def route11r45888 : Chain :=
  ⟨⟨54131781394, 208971104256⟩, 17,
    [⟨⟨28513860139, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨891058132, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨40052390770, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨38018480212, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨42770790235, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r45888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54131781394 208971104256 :=
  path (face J) hinv route11r45888 (by decide +kernel)

/-- Row (2,11), `t = 45909 + 177147z`: buyer `54156554002 + 208971104256z`. -/
def route11r45909 : Chain :=
  ⟨⟨54156554002, 208971104256⟩, 17,
    [⟨⟨45694592434, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14263454548, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6339313108, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨20035360027, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r45909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54156554002 208971104256 :=
  path (face J) hinv route11r45909 (by decide +kernel)

/-- Row (2,11), `t = 46022 + 177147z`: buyer `54289854226 + 208971104256z`. -/
def route11r46022 : Chain :=
  ⟨⟨54289854226, 208971104256⟩, 17,
    [⟨⟨4524154516, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨5648814802, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨20084674708, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨40169349595, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨19064749906, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r46022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54289854226 208971104256 :=
  path (face J) hinv route11r46022 (by decide +kernel)

/-- Row (2,11), `t = 46110 + 177147z`: buyer `54393663250 + 208971104256z`. -/
def route11r46110 : Chain :=
  ⟨⟨54393663250, 208971104256⟩, 17,
    [⟨⟨19101204091, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨2686106836, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨88431499, 339738624⟩, true, 22, 22⟩,
     ⟨⟨20123079220, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r46110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54393663250 208971104256 :=
  path (face J) hinv route11r46110 (by decide +kernel)

/-- Row (2,11), `t = 46127 + 177147z`: buyer `54413717266 + 208971104256z`. -/
def route11r46127 : Chain :=
  ⟨⟨54413717266, 208971104256⟩, 17,
    [⟨⟨24183874324, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨2830851316, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5032624564, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r46127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54413717266 208971104256 :=
  path (face J) hinv route11r46127 (by decide +kernel)

/-- Row (2,11), `t = 46314 + 177147z`: buyer `54634311442 + 208971104256z`. -/
def route11r46314 : Chain :=
  ⟨⟨54634311442, 208971104256⟩, 17,
    [⟨⟨16187944114, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨5053026907, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨34107931666, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r46314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54634311442 208971104256 :=
  path (face J) hinv route11r46314 (by decide +kernel)

/-- Row (2,11), `t = 46321 + 177147z`: buyer `54642568978 + 208971104256z`. -/
def route11r46321 : Chain :=
  ⟨⟨54642568978, 208971104256⟩, 17,
    [⟨⟨11371028923, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10107581275, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r46321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54642568978 208971104256 :=
  path (face J) hinv route11r46321 (by decide +kernel)

/-- Row (2,11), `t = 46377 + 177147z`: buyer `54708629266 + 208971104256z`. -/
def route11r46377 : Chain :=
  ⟨⟨54708629266, 208971104256⟩, 17,
    [⟨⟨20239601707, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9605904715, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨25615745938, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r46377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54708629266 208971104256 :=
  path (face J) hinv route11r46377 (by decide +kernel)

/-- Row (2,11), `t = 46383 + 177147z`: buyer `54715707154 + 208971104256z`. -/
def route11r46383 : Chain :=
  ⟨⟨54715707154, 208971104256⟩, 17,
    [⟨⟨2530277524, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3202382548, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨20242220212, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r46383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54715707154 208971104256 :=
  path (face J) hinv route11r46383 (by decide +kernel)

/-- Row (2,11), `t = 46508 + 177147z`: buyer `54863163154 + 208971104256z`. -/
def route11r46508 : Chain :=
  ⟨⟨54863163154, 208971104256⟩, 17,
    [⟨⟨4571930260, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨451548667, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨15222578923, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨10148385970, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨45667736884, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r46508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54863163154 208971104256 :=
  path (face J) hinv route11r46508 (by decide +kernel)

/-- Row (2,11), `t = 46683 + 177147z`: buyer `55069601554 + 208971104256z`. -/
def route11r46683 : Chain :=
  ⟨⟨55069601554, 208971104256⟩, 17,
    [⟨⟨46464976306, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨10186572187, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9669285298, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨34379681140, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r46683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55069601554 208971104256 :=
  path (face J) hinv route11r46683 (by decide +kernel)

/-- Row (2,11), `t = 46751 + 177147z`: buyer `55149817618 + 208971104256z`. -/
def route11r46751 : Chain :=
  ⟨⟨55149817618, 208971104256⟩, 17,
    [⟨⟨4595818132, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨10201410226, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨20402820523, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19366739794, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r46751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55149817618 208971104256 :=
  path (face J) hinv route11r46751 (by decide +kernel)

/-- Row (2,11), `t = 46966 + 177147z`: buyer `55403441938 + 208971104256z`. -/
def route11r46966 : Chain :=
  ⟨⟨55403441938, 208971104256⟩, 17,
    [⟨⟨16415834635, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨3843121780, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨40993299019, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r46966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55403441938 208971104256 :=
  path (face J) hinv route11r46966 (by decide +kernel)

/-- Row (2,11), `t = 47055 + 177147z`: buyer `55508430610 + 208971104256z`. -/
def route11r47055 : Chain :=
  ⟨⟨55508430610, 208971104256⟩, 17,
    [⟨⟨17326819963, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨20535490324, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨41070980692, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r47055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55508430610 208971104256 :=
  path (face J) hinv route11r47055 (by decide +kernel)

/-- Row (2,11), `t = 47305 + 177147z`: buyer `55803342610 + 208971104256z`. -/
def route11r47305 : Chain :=
  ⟨⟨55803342610, 208971104256⟩, 17,
    [⟨⟨13064157010, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨9798117778, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨22045765195, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨41289187636, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r47305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55803342610 208971104256 :=
  path (face J) hinv route11r47305 (by decide +kernel)

/-- Row (2,11), `t = 47341 + 177147z`: buyer `55845809938 + 208971104256z`. -/
def route11r47341 : Chain :=
  ⟨⟨55845809938, 208971104256⟩, 17,
    [⟨⟨47119902130, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨23242842802, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨41320609435, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r47341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55845809938 208971104256 :=
  path (face J) hinv route11r47341 (by decide +kernel)

/-- Row (2,11), `t = 47364 + 177147z`: buyer `55872941842 + 208971104256z`. -/
def route11r47364 : Chain :=
  ⟨⟨55872941842, 208971104256⟩, 17,
    [⟨⟨47142794674, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨41340684466, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨22073260978, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨41340684475, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r47364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55872941842 208971104256 :=
  path (face J) hinv route11r47364 (by decide +kernel)

/-- Row (2,11), `t = 47455 + 177147z`: buyer `55980289810 + 208971104256z`. -/
def route11r47455 : Chain :=
  ⟨⟨55980289810, 208971104256⟩, 17,
    [⟨⟨47233369522, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨23298812884, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11649406555, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨26211163924, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨20710055899, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r47455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55980289810 208971104256 :=
  path (face J) hinv route11r47455 (by decide +kernel)

/-- Row (2,11), `t = 47716 + 177147z`: buyer `56288177938 + 208971104256z`. -/
def route11r47716 : Chain :=
  ⟨⟨56288177938, 208971104256⟩, 17,
    [⟨⟨47493150130, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨13177662139, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3904492402, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨41647919851, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r47716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56288177938 208971104256 :=
  path (face J) hinv route11r47716 (by decide +kernel)

/-- Row (2,11), `t = 47910 + 177147z`: buyer `56517029650 + 208971104256z`. -/
def route11r47910 : Chain :=
  ⟨⟨56517029650, 208971104256⟩, 17,
    [⟨⟨23522202226, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3307809691, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨41817248443, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r47910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56517029650 208971104256 :=
  path (face J) hinv route11r47910 (by decide +kernel)

/-- Row (2,11), `t = 48012 + 177147z`: buyer `56637353746 + 208971104256z`. -/
def route11r48012 : Chain :=
  ⟨⟨56637353746, 208971104256⟩, 17,
    [⟨⟨31429707634, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨5593812715, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨22375250866, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨41906276875, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r48012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56637353746 208971104256 :=
  path (face J) hinv route11r48012 (by decide +kernel)

/-- Row (2,11), `t = 48093 + 177147z`: buyer `56732905234 + 208971104256z`. -/
def route11r48093 : Chain :=
  ⟨⟨56732905234, 208971104256⟩, 17,
    [⟨⟨53127110107, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2659354930, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9961333138, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3735499915, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨20988487963, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r48093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56732905234 208971104256 :=
  path (face J) hinv route11r48093 (by decide +kernel)

/-- Row (2,11), `t = 48124 + 177147z`: buyer `56769474322 + 208971104256z`. -/
def route11r48124 : Chain :=
  ⟨⟨56769474322, 208971104256⟩, 17,
    [⟨⟨11213723314, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨525643282, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨42004033588, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r48124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56769474322 208971104256 :=
  path (face J) hinv route11r48124 (by decide +kernel)

/-- Row (2,11), `t = 48212 + 177147z`: buyer `56873283346 + 208971104256z`. -/
def route11r48212 : Chain :=
  ⟨⟨56873283346, 208971104256⟩, 17,
    [⟨⟨4739440276, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨9478880587, 34828517376⟩, false, 16, 16⟩,
     ⟨⟨21040421275, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨50554029844, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨351069643, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨12638507410, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r48212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56873283346 208971104256 :=
  path (face J) hinv route11r48212 (by decide +kernel)

/-- Row (2,11), `t = 48294 + 177147z`: buyer `56970014482 + 208971104256z`. -/
def route11r48294 : Chain :=
  ⟨⟨56970014482, 208971104256⟩, 17,
    [⟨⟨27038502964, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨35566099570, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨10989586, 40310784⟩, true, 11, 11⟩,
     ⟨⟨1975894516, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨21076207156, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r48294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56970014482 208971104256 :=
  path (face J) hinv route11r48294 (by decide +kernel)

/-- Row (2,11), `t = 48318 + 177147z`: buyer `56998326034 + 208971104256z`. -/
def route11r48318 : Chain :=
  ⟨⟨56998326034, 208971104256⟩, 17,
    [⟨⟨30023809579, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1055524555, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨12666294667, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨10543340539, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨45035714395, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r48318_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56998326034 208971104256 :=
  path (face J) hinv route11r48318 (by decide +kernel)

/-- Row (2,11), `t = 48414 + 177147z`: buyer `57111572242 + 208971104256z`. -/
def route11r48414 : Chain :=
  ⟨⟨57111572242, 208971104256⟩, 17,
    [⟨⟨42257153611, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1485603019, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨35654473387, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r48414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57111572242 208971104256 :=
  path (face J) hinv route11r48414 (by decide +kernel)

/-- Row (2,11), `t = 48433 + 177147z`: buyer `57133985554 + 208971104256z`. -/
def route11r48433 : Chain :=
  ⟨⟨57133985554, 208971104256⟩, 17,
    [⟨⟨48206800306, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨23778977266, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨42273737371, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r48433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57133985554 208971104256 :=
  path (face J) hinv route11r48433 (by decide +kernel)

/-- Row (2,11), `t = 48437 + 177147z`: buyer `57138704146 + 208971104256z`. -/
def route11r48437 : Chain :=
  ⟨⟨57138704146, 208971104256⟩, 17,
    [⟨⟨4761558676, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨10569307195, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨50789959444, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨11890470331, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨12697489810, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r48437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57138704146 208971104256 :=
  path (face J) hinv route11r48437 (by decide +kernel)

/-- Row (2,11), `t = 48558 + 177147z`: buyer `57281441554 + 208971104256z`. -/
def route11r48558 : Chain :=
  ⟨⟨57281441554, 208971104256⟩, 17,
    [⟨⟨40230587179, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨3771617554, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨745010875, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨42382840843, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r48558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57281441554 208971104256 :=
  path (face J) hinv route11r48558 (by decide +kernel)

/-- Row (2,11), `t = 48601 + 177147z`: buyer `57332166418 + 208971104256z`. -/
def route11r48601 : Chain :=
  ⟨⟨57332166418, 208971104256⟩, 17,
    [⟨⟨31815279307, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨838879435, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨11324872468, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2651273236, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨53688283867, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r48601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57332166418 208971104256 :=
  path (face J) hinv route11r48601 (by decide +kernel)

/-- Row (2,11), `t = 48639 + 177147z`: buyer `57376993042 + 208971104256z`. -/
def route11r48639 : Chain :=
  ⟨⟨57376993042, 208971104256⟩, 17,
    [⟨⟨30223272052, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨40297696075, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨21226769947, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r48639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57376993042 208971104256 :=
  path (face J) hinv route11r48639 (by decide +kernel)

/-- Row (2,11), `t = 48670 + 177147z`: buyer `57413562130 + 208971104256z`. -/
def route11r48670 : Chain :=
  ⟨⟨57413562130, 208971104256⟩, 17,
    [⟨⟨48442693042, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨42480597547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨42480597556, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r48670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57413562130 208971104256 :=
  path (face J) hinv route11r48670 (by decide +kernel)

/-- Row (2,11), `t = 48706 + 177147z`: buyer `57456029458 + 208971104256z`. -/
def route11r48706 : Chain :=
  ⟨⟨57456029458, 208971104256⟩, 17,
    [⟨⟨15132452203, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨15942007090, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨42512019355, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r48706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57456029458 208971104256 :=
  path (face J) hinv route11r48706 (by decide +kernel)

/-- Row (2,11), `t = 48751 + 177147z`: buyer `57509113618 + 208971104256z`. -/
def route11r48751 : Chain :=
  ⟨⟨57509113618, 208971104256⟩, 17,
    [⟨⟨17951328244, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨21275648299, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r48751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57509113618 208971104256 :=
  path (face J) hinv route11r48751 (by decide +kernel)

/-- Row (2,11), `t = 48885 + 177147z`: buyer `57667186450 + 208971104256z`. -/
def route11r48885 : Chain :=
  ⟨⟨57667186450, 208971104256⟩, 17,
    [⟨⟨4500167572, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1500055858, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨42668255602, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨12000446866, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨45564196699, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r48885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57667186450 208971104256 :=
  path (face J) hinv route11r48885 (by decide +kernel)

/-- Row (2,11), `t = 48913 + 177147z`: buyer `57700216594 + 208971104256z`. -/
def route11r48913 : Chain :=
  ⟨⟨57700216594, 208971104256⟩, 17,
    [⟨⟨6003660187, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3377058859, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨42692694706, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r48913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57700216594 208971104256 :=
  path (face J) hinv route11r48913 (by decide +kernel)

/-- Row (2,11), `t = 48943 + 177147z`: buyer `57735606034 + 208971104256z`. -/
def route11r48943 : Chain :=
  ⟨⟨57735606034, 208971104256⟩, 17,
    [⟨⟨34213692466, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨9011013652, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨42718879540, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r48943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57735606034 208971104256 :=
  path (face J) hinv route11r48943 (by decide +kernel)

/-- Row (2,11), `t = 48952 + 177147z`: buyer `57746222866 + 208971104256z`. -/
def route11r48952 : Chain :=
  ⟨⟨57746222866, 208971104256⟩, 17,
    [⟨⟨21363367474, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3802220434, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨17109991954, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨30417763483, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r48952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57746222866 208971104256 :=
  path (face J) hinv route11r48952 (by decide +kernel)

/-- Row (2,11), `t = 48966 + 177147z`: buyer `57762737938 + 208971104256z`. -/
def route11r48966 : Chain :=
  ⟨⟨57762737938, 208971104256⟩, 17,
    [⟨⟨21369477268, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9015248242, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨28881369010, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨48081323890, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨45639694171, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r48966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57762737938 208971104256 :=
  path (face J) hinv route11r48966 (by decide +kernel)

/-- Row (2,11), `t = 49049 + 177147z`: buyer `57860648722 + 208971104256z`. -/
def route11r49049 : Chain :=
  ⟨⟨57860648722, 208971104256⟩, 17,
    [⟨⟨42811399243, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨21405699604, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨42811399090, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨12857921938, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r49049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57860648722 208971104256 :=
  path (face J) hinv route11r49049 (by decide +kernel)

/-- Row (2,11), `t = 49237 + 177147z`: buyer `58082422546 + 208971104256z`. -/
def route11r49237 : Chain :=
  ⟨⟨58082422546, 208971104256⟩, 17,
    [⟨⟨27195427819, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2722613554, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨15297428116, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨566571403, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨5371936363, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r49237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58082422546 208971104256 :=
  path (face J) hinv route11r49237 (by decide +kernel)

/-- Row (2,11), `t = 49251 + 177147z`: buyer `58098937618 + 208971104256z`. -/
def route11r49251 : Chain :=
  ⟨⟨58098937618, 208971104256⟩, 17,
    [⟨⟨49020978610, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21493855243, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10746927604, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13601580274, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r49251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58098937618 208971104256 :=
  path (face J) hinv route11r49251 (by decide +kernel)

/-- Row (2,11), `t = 49252 + 177147z`: buyer `58100117266 + 208971104256z`. -/
def route11r49252 : Chain :=
  ⟨⟨58100117266, 208971104256⟩, 17,
    [⟨⟨42988583323, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r49252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58100117266 208971104256 :=
  path (face J) hinv route11r49252 (by decide +kernel)

/-- Row (2,11), `t = 49354 + 177147z`: buyer `58220441362 + 208971104256z`. -/
def route11r49354 : Chain :=
  ⟨⟨58220441362, 208971104256⟩, 17,
    [⟨⟨48462313195, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨12115578331, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9086683771, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨10222519195, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨43077611755, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r49354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58220441362 208971104256 :=
  path (face J) hinv route11r49354 (by decide +kernel)

/-- Row (2,11), `t = 49642 + 177147z`: buyer `58560179986 + 208971104256z`. -/
def route11r49642 : Chain :=
  ⟨⟨58560179986, 208971104256⟩, 17,
    [⟨⟨7711628635, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2284927003, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨43328985778, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨16248369835, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨21664493074, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r49642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58560179986 208971104256 :=
  path (face J) hinv route11r49642 (by decide +kernel)

/-- Row (2,11), `t = 49912 + 177147z`: buyer `58878684946 + 208971104256z`. -/
def route11r49912 : Chain :=
  ⟨⟨58878684946, 208971104256⟩, 17,
    [⟨⟨24505115410, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨43564649716, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨16559630164, 58773123072⟩, true, 12, 12⟩,
     ⟨⟨21782324827, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r49912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58878684946 208971104256 :=
  path (face J) hinv route11r49912 (by decide +kernel)

/-- Row (2,11), `t = 50659 + 177147z`: buyer `59759882002 + 208971104256z`. -/
def route11r50659 : Chain :=
  ⟨⟨59759882002, 208971104256⟩, 17,
    [⟨⟨15739228171, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨33162489010, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨18653900212, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨22108326004, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r50659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59759882002 208971104256 :=
  path (face J) hinv route11r50659 (by decide +kernel)

/-- Row (2,11), `t = 50751 + 177147z`: buyer `59868409618 + 208971104256z`. -/
def route11r50751 : Chain :=
  ⟨⟨59868409618, 208971104256⟩, 17,
    [⟨⟨2768559508, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨194664340, 679477248⟩, false, 23, 23⟩,
     ⟨⟨9343888372, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨15767811604, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨28031665042, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r50751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59868409618 208971104256 :=
  path (face J) hinv route11r50751 (by decide +kernel)

/-- Row (2,11), `t = 50801 + 177147z`: buyer `59927392018 + 208971104256z`. -/
def route11r50801 : Chain :=
  ⟨⟨59927392018, 208971104256⟩, 17,
    [⟨⟨15783346036, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5918754763, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨5918754772, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨44340593554, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r50801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59927392018 208971104256 :=
  path (face J) hinv route11r50801 (by decide +kernel)

/-- Row (2,11), `t = 50923 + 177147z`: buyer `60071309074 + 208971104256z`. -/
def route11r50923 : Chain :=
  ⟨⟨60071309074, 208971104256⟩, 17,
    [⟨⟨37502222482, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨14063333428, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨44447078539, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r50923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60071309074 208971104256 :=
  path (face J) hinv route11r50923 (by decide +kernel)

/-- Row (2,11), `t = 51081 + 177147z`: buyer `60257693458 + 208971104256z`. -/
def route11r51081 : Chain :=
  ⟨⟨60257693458, 208971104256⟩, 17,
    [⟨⟨10580226004, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨44584985044, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨17854131412, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨44584985332, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60257693458 208971104256 :=
  path (face J) hinv route11r51081 (by decide +kernel)

/-- Row (2,11), `t = 51265 + 177147z`: buyer `60474748690 + 208971104256z`. -/
def route11r51265 : Chain :=
  ⟨⟨60474748690, 208971104256⟩, 17,
    [⟨⟨44745585643, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60474748690 208971104256 :=
  path (face J) hinv route11r51265 (by decide +kernel)

/-- Row (2,11), `t = 51280 + 177147z`: buyer `60492443410 + 208971104256z`. -/
def route11r51280 : Chain :=
  ⟨⟨60492443410, 208971104256⟩, 17,
    [⟨⟨51040499122, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨22379339026, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r51280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60492443410 208971104256 :=
  path (face J) hinv route11r51280 (by decide +kernel)

/-- Row (2,11), `t = 51317 + 177147z`: buyer `60536090386 + 208971104256z`. -/
def route11r51317 : Chain :=
  ⟨⟨60536090386, 208971104256⟩, 17,
    [⟨⟨5044674196, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨22395486322, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨44790972724, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨18896191732, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨13452464530, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r51317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60536090386 208971104256 :=
  path (face J) hinv route11r51317 (by decide +kernel)

/-- Row (2,11), `t = 51538 + 177147z`: buyer `60796792594 + 208971104256z`. -/
def route11r51538 : Chain :=
  ⟨⟨60796792594, 208971104256⟩, 17,
    [⟨⟨18977569138, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨3558294226, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1125866539, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨11245966642, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨44983867627, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60796792594 208971104256 :=
  path (face J) hinv route11r51538 (by decide +kernel)

/-- Row (2,11), `t = 51604 + 177147z`: buyer `60874649362 + 208971104256z`. -/
def route11r51604 : Chain :=
  ⟨⟨60874649362, 208971104256⟩, 17,
    [⟨⟨51362985394, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨45041474251, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨703773019, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5630184370, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨45041474260, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60874649362 208971104256 :=
  path (face J) hinv route11r51604 (by decide +kernel)

/-- Row (2,11), `t = 51663 + 177147z`: buyer `60944248594 + 208971104256z`. -/
def route11r51663 : Chain :=
  ⟨⟨60944248594, 208971104256⟩, 17,
    [⟨⟨7133848939, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨38047194388, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨22546485307, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45092971099, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60944248594 208971104256 :=
  path (face J) hinv route11r51663 (by decide +kernel)

/-- Row (2,11), `t = 51742 + 177147z`: buyer `61037440786 + 208971104256z`. -/
def route11r51742 : Chain :=
  ⟨⟨61037440786, 208971104256⟩, 17,
    [⟨⟨12701791252, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨167455252, 573308928⟩, false, 18, 18⟩,
     ⟨⟨45161924500, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨45161924491, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r51742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61037440786 208971104256 :=
  path (face J) hinv route11r51742 (by decide +kernel)

/-- Row (2,11), `t = 51751 + 177147z`: buyer `61048057618 + 208971104256z`. -/
def route11r51751 : Chain :=
  ⟨⟨61048057618, 208971104256⟩, 17,
    [⟨⟨36176626738, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨19056000916, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨22584889972, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r51751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61048057618 208971104256 :=
  path (face J) hinv route11r51751 (by decide +kernel)

/-- Row (2,11), `t = 51811 + 177147z`: buyer `61118836498 + 208971104256z`. -/
def route11r51811 : Chain :=
  ⟨⟨61118836498, 208971104256⟩, 17,
    [⟨⟨45222149611, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61118836498 208971104256 :=
  path (face J) hinv route11r51811 (by decide +kernel)

/-- Row (2,11), `t = 51846 + 177147z`: buyer `61160124178 + 208971104256z`. -/
def route11r51846 : Chain :=
  ⟨⟨61160124178, 208971104256⟩, 17,
    [⟨⟨51603854770, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨5369338747, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨22626349291, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r51846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61160124178 208971104256 :=
  path (face J) hinv route11r51846 (by decide +kernel)

/-- Row (2,11), `t = 51877 + 177147z`: buyer `61196693266 + 208971104256z`. -/
def route11r51877 : Chain :=
  ⟨⟨61196693266, 208971104256⟩, 17,
    [⟨⟨32235295195, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨22639878100, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45279756244, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61196693266 208971104256 :=
  path (face J) hinv route11r51877 (by decide +kernel)

/-- Row (2,11), `t = 51936 + 177147z`: buyer `61266292498 + 208971104256z`. -/
def route11r51936 : Chain :=
  ⟨⟨61266292498, 208971104256⟩, 17,
    [⟨⟨45331253083, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r51936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61266292498 208971104256 :=
  path (face J) hinv route11r51936 (by decide +kernel)

/-- Row (2,11), `t = 52024 + 177147z`: buyer `61370101522 + 208971104256z`. -/
def route11r52024 : Chain :=
  ⟨⟨61370101522, 208971104256⟩, 17,
    [⟨⟨12122489179, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨45408061963, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨34056047026, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨22704030964, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r52024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61370101522 208971104256 :=
  path (face J) hinv route11r52024 (by decide +kernel)

/-- Row (2,11), `t = 52142 + 177147z`: buyer `61509299986 + 208971104256z`. -/
def route11r52142 : Chain :=
  ⟨⟨61509299986, 208971104256⟩, 17,
    [⟨⟨5125774996, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨22755527794, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22755527803, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r52142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61509299986 208971104256 :=
  path (face J) hinv route11r52142 (by decide +kernel)

/-- Row (2,11), `t = 52143 + 177147z`: buyer `61510479634 + 208971104256z`. -/
def route11r52143 : Chain :=
  ⟨⟨61510479634, 208971104256⟩, 17,
    [⟨⟨28800517195, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨284770738, 967458816⟩, false, 14, 14⟩,
     ⟨⟨11377982107, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r52143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61510479634 208971104256 :=
  path (face J) hinv route11r52143 (by decide +kernel)

/-- Row (2,11), `t = 52288 + 177147z`: buyer `61681528594 + 208971104256z`. -/
def route11r52288 : Chain :=
  ⟨⟨61681528594, 208971104256⟩, 17,
    [⟨⟨43320908971, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨112814866, 382205952⟩, true, 19, 19⟩,
     ⟨⟨571125268, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨14440303099, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨45638488459, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r52288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61681528594 208971104256 :=
  path (face J) hinv route11r52288 (by decide +kernel)

/-- Row (2,11), `t = 52297 + 177147z`: buyer `61692145426 + 208971104256z`. -/
def route11r52297 : Chain :=
  ⟨⟨61692145426, 208971104256⟩, 17,
    [⟨⟨28885576978, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨451337140, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨22823171956, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r52297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61692145426 208971104256 :=
  path (face J) hinv route11r52297 (by decide +kernel)

/-- Row (2,11), `t = 52305 + 177147z`: buyer `61701582610 + 208971104256z`. -/
def route11r52305 : Chain :=
  ⟨⟨61701582610, 208971104256⟩, 17,
    [⟨⟨45653326516, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨16250622580, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r52305_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61701582610 208971104256 :=
  path (face J) hinv route11r52305 (by decide +kernel)

/-- Row (2,11), `t = 52392 + 177147z`: buyer `61804211986 + 208971104256z`. -/
def route11r52392 : Chain :=
  ⟨⟨61804211986, 208971104256⟩, 17,
    [⟨⟨14469024466, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2712942091, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨57876097906, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨22864631275, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r52392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61804211986 208971104256 :=
  path (face J) hinv route11r52392 (by decide +kernel)

/-- Row (2,11), `t = 52586 + 177147z`: buyer `62033063698 + 208971104256z`. -/
def route11r52586 : Chain :=
  ⟨⟨62033063698, 208971104256⟩, 17,
    [⟨⟨5169421972, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨10338843979, 34828517376⟩, false, 16, 16⟩,
     ⟨⟨52340397643, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨22949295634, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9681734098, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨25817957515, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13785125266, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r52586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62033063698 208971104256 :=
  path (face J) hinv route11r52586 (by decide +kernel)

/-- Row (2,11), `t = 52607 + 177147z`: buyer `62057836306 + 208971104256z`. -/
def route11r52607 : Chain :=
  ⟨⟨62057836306, 208971104256⟩, 17,
    [⟨⟨5171486356, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨22958460235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9193753531, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨51656535595, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨45916920523, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r52607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62057836306 208971104256 :=
  path (face J) hinv route11r52607 (by decide +kernel)

/-- Row (2,11), `t = 52665 + 177147z`: buyer `62126255890 + 208971104256z`. -/
def route11r52665 : Chain :=
  ⟨⟨62126255890, 208971104256⟩, 17,
    [⟨⟨19392557851, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨22983772267, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r52665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62126255890 208971104256 :=
  path (face J) hinv route11r52665 (by decide +kernel)

/-- Row (2,11), `t = 52834 + 177147z`: buyer `62325616402 + 208971104256z`. -/
def route11r52834 : Chain :=
  ⟨⟨62325616402, 208971104256⟩, 17,
    [⟨⟨12311232859, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2431848466, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4323286162, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨46115052427, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r52834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62325616402 208971104256 :=
  path (face J) hinv route11r52834 (by decide +kernel)

/-- Row (2,11), `t = 52840 + 177147z`: buyer `62332694290 + 208971104256z`. -/
def route11r52840 : Chain :=
  ⟨⟨62332694290, 208971104256⟩, 17,
    [⟨⟨23060144683, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨46120289419, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4104210322, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨18468946450, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨32833682587, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r52840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62332694290 208971104256 :=
  path (face J) hinv route11r52840 (by decide +kernel)

/-- Row (2,11), `t = 53125 + 177147z`: buyer `62668893970 + 208971104256z`. -/
def route11r53125 : Chain :=
  ⟨⟨62668893970, 208971104256⟩, 17,
    [⟨⟨49516163092, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨23184522667, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13041293995, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨23184522811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2898065332, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r53125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62668893970 208971104256 :=
  path (face J) hinv route11r53125 (by decide +kernel)

/-- Row (2,11), `t = 53277 + 177147z`: buyer `62848200466 + 208971104256z`. -/
def route11r53277 : Chain :=
  ⟨⟨62848200466, 208971104256⟩, 17,
    [⟨⟨53028169138, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨23250857563, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5517537499, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨16552612468, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r53277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62848200466 208971104256 :=
  path (face J) hinv route11r53277 (by decide +kernel)

/-- Row (2,11), `t = 53329 + 177147z`: buyer `62909542162 + 208971104256z`. -/
def route11r53329 : Chain :=
  ⟨⟨62909542162, 208971104256⟩, 17,
    [⟨⟨53079926194, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨5818387771, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26182745227, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨23273551090, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r53329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62909542162 208971104256 :=
  path (face J) hinv route11r53329 (by decide +kernel)

/-- Row (2,11), `t = 53364 + 177147z`: buyer `62950829842 + 208971104256z`. -/
def route11r53364 : Chain :=
  ⟨⟨62950829842, 208971104256⟩, 17,
    [⟨⟨53114762674, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨22106189899, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨23288825611, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11644412788, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r53364_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62950829842 208971104256 :=
  path (face J) hinv route11r53364 (by decide +kernel)

/-- Row (2,11), `t = 53430 + 177147z`: buyer `63028686610 + 208971104256z`. -/
def route11r53430 : Chain :=
  ⟨⟨63028686610, 208971104256⟩, 17,
    [⟨⟨53180454322, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨26232332500, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨46635257620, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨34976443339, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨29511374068, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r53430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63028686610 208971104256 :=
  path (face J) hinv route11r53430 (by decide +kernel)

/-- Row (2,11), `t = 53509 + 177147z`: buyer `63121878802 + 208971104256z`. -/
def route11r53509 : Chain :=
  ⟨⟨63121878802, 208971104256⟩, 17,
    [⟨⟨22166256466, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨46704211156, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨19703339092, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r53509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63121878802 208971104256 :=
  path (face J) hinv route11r53509 (by decide +kernel)

/-- Row (2,11), `t = 53515 + 177147z`: buyer `63128956690 + 208971104256z`. -/
def route11r53515 : Chain :=
  ⟨⟨63128956690, 208971104256⟩, 17,
    [⟨⟨23354724052, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨46709448148, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨52548129163, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r53515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63128956690 208971104256 :=
  path (face J) hinv route11r53515 (by decide +kernel)

/-- Row (2,11), `t = 53625 + 177147z`: buyer `63258717970 + 208971104256z`. -/
def route11r53625 : Chain :=
  ⟨⟨63258717970, 208971104256⟩, 17,
    [⟨⟨33321464587, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨11701364788, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5850682507, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12495549268, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨14809539826, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r53625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63258717970 208971104256 :=
  path (face J) hinv route11r53625 (by decide +kernel)

/-- Row (2,11), `t = 53637 + 177147z`: buyer `63272873746 + 208971104256z`. -/
def route11r53637 : Chain :=
  ⟨⟨63272873746, 208971104256⟩, 17,
    [⟨⟨11703983275, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1462997908, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11703983284, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r53637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63272873746 208971104256 :=
  path (face J) hinv route11r53637 (by decide +kernel)

/-- Row (2,11), `t = 53757 + 177147z`: buyer `63414431506 + 208971104256z`. -/
def route11r53757 : Chain :=
  ⟨⟨63414431506, 208971104256⟩, 17,
    [⟨⟨33403486555, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨23460334804, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9897328747, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨8797626091, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨23460336235, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r53757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63414431506 208971104256 :=
  path (face J) hinv route11r53757 (by decide +kernel)

/-- Row (2,11), `t = 53812 + 177147z`: buyer `63479312146 + 208971104256z`. -/
def route11r53812 : Chain :=
  ⟨⟨63479312146, 208971104256⟩, 17,
    [⟨⟨11742169492, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6604970347, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4179707794, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨18808685074, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨33437662363, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r53812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63479312146 208971104256 :=
  path (face J) hinv route11r53812 (by decide +kernel)

/-- Row (2,11), `t = 53824 + 177147z`: buyer `63493467922 + 208971104256z`. -/
def route11r53824 : Chain :=
  ⟨⟨63493467922, 208971104256⟩, 17,
    [⟨⟨53572613554, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨18812879380, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨46979151931, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r53824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63493467922 208971104256 :=
  path (face J) hinv route11r53824 (by decide +kernel)

/-- Row (2,11), `t = 53918 + 177147z`: buyer `63604354834 + 208971104256z`. -/
def route11r53918 : Chain :=
  ⟨⟨63604354834, 208971104256⟩, 17,
    [⟨⟨5300362900, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨23530598875, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26471923732, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨14134301074, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r53918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63604354834 208971104256 :=
  path (face J) hinv route11r53918 (by decide +kernel)

/-- Row (2,11), `t = 53949 + 177147z`: buyer `63640923922 + 208971104256z`. -/
def route11r53949 : Chain :=
  ⟨⟨63640923922, 208971104256⟩, 17,
    [⟨⟨44697054898, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨12571046740, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨23544127252, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨47088255403, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r53949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63640923922 208971104256 :=
  path (face J) hinv route11r53949 (by decide +kernel)

/-- Row (2,11), `t = 54146 + 177147z`: buyer `63873314578 + 208971104256z`. -/
def route11r54146 : Chain :=
  ⟨⟨63873314578, 208971104256⟩, 17,
    [⟨⟨28388139796, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨9462713266, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨9462713275, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨11815050619, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r54146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63873314578 208971104256 :=
  path (face J) hinv route11r54146 (by decide +kernel)

/-- Row (2,11), `t = 54222 + 177147z`: buyer `63962967826 + 208971104256z`. -/
def route11r54222 : Chain :=
  ⟨⟨63962967826, 208971104256⟩, 17,
    [⟨⟨22461618331, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨47326537387, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r54222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63962967826 208971104256 :=
  path (face J) hinv route11r54222 (by decide +kernel)

/-- Row (2,11), `t = 54271 + 177147z`: buyer `64020770578 + 208971104256z`. -/
def route11r54271 : Chain :=
  ⟨⟨64020770578, 208971104256⟩, 17,
    [⟨⟨23684652946, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9002920852, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨740145403, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨59951777842, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r54271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64020770578 208971104256 :=
  path (face J) hinv route11r54271 (by decide +kernel)

/-- Row (2,11), `t = 54272 + 177147z`: buyer `64021950226 + 208971104256z`. -/
def route11r54272 : Chain :=
  ⟨⟨64021950226, 208971104256⟩, 17,
    [⟨⟨28454200084, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨47370178738, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨13504630132, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨25292622322, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨53291451124, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r54272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64021950226 208971104256 :=
  path (face J) hinv route11r54272 (by decide +kernel)

/-- Row (2,11), `t = 54298 + 177147z`: buyer `64052621074 + 208971104256z`. -/
def route11r54298 : Chain :=
  ⟨⟨64052621074, 208971104256⟩, 17,
    [⟨⟨22493101483, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨527182066, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨937212562, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨47392872283, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨33739652251, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r54298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64052621074 208971104256 :=
  path (face J) hinv route11r54298 (by decide +kernel)

/-- Row (2,11), `t = 54393 + 177147z`: buyer `64164687634 + 208971104256z`. -/
def route11r54393 : Chain :=
  ⟨⟨64164687634, 208971104256⟩, 17,
    [⟨⟨54138955186, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨11266227730, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨47475790939, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨50698024795, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r54393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64164687634 208971104256 :=
  path (face J) hinv route11r54393 (by decide +kernel)

/-- Row (2,11), `t = 54435 + 177147z`: buyer `64214232850 + 208971104256z`. -/
def route11r54435 : Chain :=
  ⟨⟨64214232850, 208971104256⟩, 17,
    [⟨⟨6681438235, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨12684292948, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨17817169195, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨23756224852, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r54435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64214232850 208971104256 :=
  path (face J) hinv route11r54435 (by decide +kernel)

/-- Row (2,11), `t = 54438 + 177147z`: buyer `64217771794 + 208971104256z`. -/
def route11r54438 : Chain :=
  ⟨⟨64217771794, 208971104256⟩, 17,
    [⟨⟨60136258123, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨6681806452, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨23757534091, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r54438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64217771794 208971104256 :=
  path (face J) hinv route11r54438 (by decide +kernel)

/-- Row (2,11), `t = 54439 + 177147z`: buyer `64218951442 + 208971104256z`. -/
def route11r54439 : Chain :=
  ⟨⟨64218951442, 208971104256⟩, 17,
    [⟨⟨33827266603, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨5939492626, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26727716818, 86973087744⟩, true, 30, 30⟩], 17⟩

theorem row11r54439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64218951442 208971104256 :=
  path (face J) hinv route11r54439 (by decide +kernel)

/-- Row (2,11), `t = 54574 + 177147z`: buyer `64378203922 + 208971104256z`. -/
def route11r54574 : Chain :=
  ⟨⟨64378203922, 208971104256⟩, 17,
    [⟨⟨11303717554, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨23816886418, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨47633772763, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r54574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64378203922 208971104256 :=
  path (face J) hinv route11r54574 (by decide +kernel)

/-- Row (2,11), `t = 54708 + 177147z`: buyer `64536276754 + 208971104256z`. -/
def route11r54708 : Chain :=
  ⟨⟨64536276754, 208971104256⟩, 17,
    [⟨⟨17906524372, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨26230258, 84934656⟩, false, 20, 20⟩,
     ⟨⟨26859786004, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨23875365844, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r54708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64536276754 208971104256 :=
  path (face J) hinv route11r54708 (by decide +kernel)

/-- Row (2,11), `t = 54729 + 177147z`: buyer `64561049362 + 208971104256z`. -/
def route11r54729 : Chain :=
  ⟨⟨64561049362, 208971104256⟩, 17,
    [⟨⟨53740193707, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨23884529995, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3188199979, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨11942265268, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r54729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64561049362 208971104256 :=
  path (face J) hinv route11r54729 (by decide +kernel)

/-- Row (2,11), `t = 54857 + 177147z`: buyer `64712044306 + 208971104256z`. -/
def route11r54857 : Chain :=
  ⟨⟨64712044306, 208971104256⟩, 17,
    [⟨⟨28760908564, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨8977646836, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨47880783028, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r54857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64712044306 208971104256 :=
  path (face J) hinv route11r54857 (by decide +kernel)

/-- Row (2,11), `t = 54880 + 177147z`: buyer `64739176210 + 208971104256z`. -/
def route11r54880 : Chain :=
  ⟨⟨64739176210, 208971104256⟩, 17,
    [⟨⟨23950429012, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13156363, 42467328⟩, false, 19, 19⟩,
     ⟨⟨2397747412, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨6736058164, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨53888465323, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r54880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64739176210 208971104256 :=
  path (face J) hinv route11r54880 (by decide +kernel)

/-- Row (2,11), `t = 54978 + 177147z`: buyer `64854781714 + 208971104256z`. -/
def route11r54978 : Chain :=
  ⟨⟨64854781714, 208971104256⟩, 17,
    [⟨⟨23993197579, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23993197012, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25621642162, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨17081094772, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r54978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64854781714 208971104256 :=
  path (face J) hinv route11r54978 (by decide +kernel)

/-- Row (2,11), `t = 54981 + 177147z`: buyer `64858320658 + 208971104256z`. -/
def route11r54981 : Chain :=
  ⟨⟨64858320658, 208971104256⟩, 17,
    [⟨⟨19217280178, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨3040233778, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2249485012, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨11997253396, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨23994506836, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r54981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64858320658 208971104256 :=
  path (face J) hinv route11r54981 (by decide +kernel)

/-- Row (2,11), `t = 55130 + 177147z`: buyer `65034088210 + 208971104256z`. -/
def route11r55130 : Chain :=
  ⟨⟨65034088210, 208971104256⟩, 17,
    [⟨⟨5419507348, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨48119065012, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r55130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65034088210 208971104256 :=
  path (face J) hinv route11r55130 (by decide +kernel)

/-- Row (2,11), `t = 55204 + 177147z`: buyer `65121382162 + 208971104256z`. -/
def route11r55204 : Chain :=
  ⟨⟨65121382162, 208971104256⟩, 17,
    [⟨⟨45736828075, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨317616859, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨24091827346, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5717103508, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨36137740699, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r55204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65121382162 208971104256 :=
  path (face J) hinv route11r55204 (by decide +kernel)

/-- Row (2,11), `t = 55446 + 177147z`: buyer `65406856978 + 208971104256z`. -/
def route11r55446 : Chain :=
  ⟨⟨65406856978, 208971104256⟩, 17,
    [⟨⟨5104147348, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12098719675, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨48394878580, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨51679491931, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r55446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65406856978 208971104256 :=
  path (face J) hinv route11r55446 (by decide +kernel)

/-- Row (2,11), `t = 55527 + 177147z`: buyer `65502408466 + 208971104256z`. -/
def route11r55527 : Chain :=
  ⟨⟨65502408466, 208971104256⟩, 17,
    [⟨⟨6815471851, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨27261887410, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨24232788811, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨51754989403, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r55527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65502408466 208971104256 :=
  path (face J) hinv route11r55527 (by decide +kernel)

/-- Row (2,11), `t = 55593 + 177147z`: buyer `65580265234 + 208971104256z`. -/
def route11r55593 : Chain :=
  ⟨⟨65580265234, 208971104256⟩, 17,
    [⟨⟨24261592123, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30706077547, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨7676519419, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨38862379540, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨27294291154, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r55593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65580265234 208971104256 :=
  path (face J) hinv route11r55593 (by decide +kernel)

/-- Row (2,11), `t = 55653 + 177147z`: buyer `65651044114 + 208971104256z`. -/
def route11r55653 : Chain :=
  ⟨⟨65651044114, 208971104256⟩, 17,
    [⟨⟨36431665426, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24287776939, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨61478436628, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨48575553940, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r55653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65651044114 208971104256 :=
  path (face J) hinv route11r55653 (by decide +kernel)

/-- Row (2,11), `t = 55676 + 177147z`: buyer `65678176018 + 208971104256z`. -/
def route11r55676 : Chain :=
  ⟨⟨65678176018, 208971104256⟩, 17,
    [⟨⟨5125320244, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨48595628980, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r55676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65678176018 208971104256 :=
  path (face J) hinv route11r55676 (by decide +kernel)

/-- Row (2,11), `t = 55712 + 177147z`: buyer `65720643346 + 208971104256z`. -/
def route11r55712 : Chain :=
  ⟨⟨65720643346, 208971104256⟩, 17,
    [⟨⟨48627050779, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r55712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65720643346 208971104256 :=
  path (face J) hinv route11r55712 (by decide +kernel)

/-- Row (2,11), `t = 55812 + 177147z`: buyer `65838608146 + 208971104256z`. -/
def route11r55812 : Chain :=
  ⟨⟨65838608146, 208971104256⟩, 17,
    [⟨⟨34680419083, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨13700906290, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨12178583371, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18267875083, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨15413519602, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r55812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65838608146 208971104256 :=
  path (face J) hinv route11r55812 (by decide +kernel)

/-- Row (2,11), `t = 55975 + 177147z`: buyer `66030890770 + 208971104256z`. -/
def route11r55975 : Chain :=
  ⟨⟨66030890770, 208971104256⟩, 17,
    [⟨⟨24428302228, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36642453364, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r55975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66030890770 208971104256 :=
  path (face J) hinv route11r55975 (by decide +kernel)

/-- Row (2,11), `t = 56122 + 177147z`: buyer `66204299026 + 208971104256z`. -/
def route11r56122 : Chain :=
  ⟨⟨66204299026, 208971104256⟩, 17,
    [⟨⟨17436523186, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨181630450, 573308928⟩, true, 18, 18⟩,
     ⟨⟨24492455083, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r56122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66204299026 208971104256 :=
  path (face J) hinv route11r56122 (by decide +kernel)

/-- Row (2,11), `t = 56212 + 177147z`: buyer `66310467346 + 208971104256z`. -/
def route11r56212 : Chain :=
  ⟨⟨66310467346, 208971104256⟩, 17,
    [⟨⟨55949456818, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨8732242612, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨49063464667, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r56212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66310467346 208971104256 :=
  path (face J) hinv route11r56212 (by decide +kernel)

/-- Row (2,11), `t = 56284 + 177147z`: buyer `66395402002 + 208971104256z`. -/
def route11r56284 : Chain :=
  ⟨⟨66395402002, 208971104256⟩, 17,
    [⟨⟨5828951611, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨18422365627, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨49126308274, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨12281577067, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r56284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66395402002 208971104256 :=
  path (face J) hinv route11r56284 (by decide +kernel)

/-- Row (2,11), `t = 56419 + 177147z`: buyer `66554654482 + 208971104256z`. -/
def route11r56419 : Chain :=
  ⟨⟨66554654482, 208971104256⟩, 17,
    [⟨⟨12311034994, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨49244140018, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r56419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66554654482 208971104256 :=
  path (face J) hinv route11r56419 (by decide +kernel)

/-- Row (2,11), `t = 56449 + 177147z`: buyer `66590043922 + 208971104256z`. -/
def route11r56449 : Chain :=
  ⟨⟨66590043922, 208971104256⟩, 17,
    [⟨⟨39460766770, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨2598239764, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨49270324852, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r56449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66590043922 208971104256 :=
  path (face J) hinv route11r56449 (by decide +kernel)

/-- Row (2,11), `t = 56559 + 177147z`: buyer `66719805202 + 208971104256z`. -/
def route11r56559 : Chain :=
  ⟨⟨66719805202, 208971104256⟩, 17,
    [⟨⟨37024751899, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨31239634420, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨18512375995, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨24683167954, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r56559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66719805202 208971104256 :=
  path (face J) hinv route11r56559 (by decide +kernel)

/-- Row (2,11), `t = 56679 + 177147z`: buyer `66861362962 + 208971104256z`. -/
def route11r56679 : Chain :=
  ⟨⟨66861362962, 208971104256⟩, 17,
    [⟨⟨56414274994, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6183884404, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5217652468, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨17609577076, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r56679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66861362962 208971104256 :=
  path (face J) hinv route11r56679 (by decide +kernel)

/-- Row (2,11), `t = 56703 + 177147z`: buyer `66889674514 + 208971104256z`. -/
def route11r56703 : Chain :=
  ⟨⟨66889674514, 208971104256⟩, 17,
    [⟨⟨49492023067, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6606387595, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨23489378155, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r56703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66889674514 208971104256 :=
  path (face J) hinv route11r56703 (by decide +kernel)

/-- Row (2,11), `t = 56768 + 177147z`: buyer `66966351634 + 208971104256z`. -/
def route11r56768 : Chain :=
  ⟨⟨66966351634, 208971104256⟩, 17,
    [⟨⟨20903381812, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨49548756916, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r56768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66966351634 208971104256 :=
  path (face J) hinv route11r56768 (by decide +kernel)

/-- Row (2,11), `t = 56995 + 177147z`: buyer `67234131730 + 208971104256z`. -/
def route11r56995 : Chain :=
  ⟨⟨67234131730, 208971104256⟩, 17,
    [⟨⟨26561632267, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨55965249883, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨5246742187, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨49746888820, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r56995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67234131730 208971104256 :=
  path (face J) hinv route11r56995 (by decide +kernel)

/-- Row (2,11), `t = 57062 + 177147z`: buyer `67313168146 + 208971104256z`. -/
def route11r57062 : Chain :=
  ⟨⟨67313168146, 208971104256⟩, 17,
    [⟨⟨29916963604, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨9972321202, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨9972321211, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6225671035, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r57062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67313168146 208971104256 :=
  path (face J) hinv route11r57062 (by decide +kernel)

/-- Row (2,11), `t = 57094 + 177147z`: buyer `67350916882 + 208971104256z`. -/
def route11r57094 : Chain :=
  ⟨⟨67350916882, 208971104256⟩, 17,
    [⟨⟨3941891794, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3941891803, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨875975995, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨12458324692, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r57094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67350916882 208971104256 :=
  path (face J) hinv route11r57094 (by decide +kernel)

/-- Row (2,11), `t = 57432 + 177147z`: buyer `67749637906 + 208971104256z`. -/
def route11r57432 : Chain :=
  ⟨⟨67749637906, 208971104256⟩, 17,
    [⟨⟨25064157259, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20073966868, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨23791368043, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r57432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67749637906 208971104256 :=
  path (face J) hinv route11r57432 (by decide +kernel)

/-- Row (2,11), `t = 57511 + 177147z`: buyer `67842830098 + 208971104256z`. -/
def route11r57511 : Chain :=
  ⟨⟨67842830098, 208971104256⟩, 17,
    [⟨⟨12549316978, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1489005874, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨50197267954, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r57511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67842830098 208971104256 :=
  path (face J) hinv route11r57511 (by decide +kernel)

/-- Row (2,11), `t = 57679 + 177147z`: buyer `68041010962 + 208971104256z`. -/
def route11r57679 : Chain :=
  ⟨⟨68041010962, 208971104256⟩, 17,
    [⟨⟨47787376699, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨10619417044, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨21238834132, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨50343903019, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r57679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68041010962 208971104256 :=
  path (face J) hinv route11r57679 (by decide +kernel)

/-- Row (2,11), `t = 57714 + 177147z`: buyer `68082298642 + 208971104256z`. -/
def route11r57714 : Chain :=
  ⟨⟨68082298642, 208971104256⟩, 17,
    [⟨⟨42503443867, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨34041149362, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨50374452043, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5312930482, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨53793421147, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r57714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68082298642 208971104256 :=
  path (face J) hinv route11r57714 (by decide +kernel)

/-- Row (2,11), `t = 57737 + 177147z`: buyer `68109430546 + 208971104256z`. -/
def route11r57737 : Chain :=
  ⟨⟨68109430546, 208971104256⟩, 17,
    [⟨⟨60541716043, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨25197263515, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r57737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68109430546 208971104256 :=
  path (face J) hinv route11r57737 (by decide +kernel)

/-- Row (2,11), `t = 57814 + 177147z`: buyer `68200263442 + 208971104256z`. -/
def route11r57814 : Chain :=
  ⟨⟨68200263442, 208971104256⟩, 17,
    [⟨⟨57543972274, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨17962209298, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨28384725268, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨748425394, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨50461734772, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r57814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68200263442 208971104256 :=
  path (face J) hinv route11r57814 (by decide +kernel)

/-- Row (2,11), `t = 57975 + 177147z`: buyer `68390186770 + 208971104256z`. -/
def route11r57975 : Chain :=
  ⟨⟨68390186770, 208971104256⟩, 17,
    [⟨⟨57704220082, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨37951695028, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨50602260043, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r57975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68390186770 208971104256 :=
  path (face J) hinv route11r57975 (by decide +kernel)

/-- Row (2,11), `t = 58010 + 177147z`: buyer `68431474450 + 208971104256z`. -/
def route11r58010 : Chain :=
  ⟨⟨68431474450, 208971104256⟩, 17,
    [⟨⟨5702622868, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨7120238779, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨25316404363, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25316404507, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r58010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68431474450 208971104256 :=
  path (face J) hinv route11r58010 (by decide +kernel)

/-- Row (2,11), `t = 58057 + 177147z`: buyer `68486917906 + 208971104256z`. -/
def route11r58057 : Chain :=
  ⟨⟨68486917906, 208971104256⟩, 17,
    [⟨⟨12668457970, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨50673831922, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r58057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68486917906 208971104256 :=
  path (face J) hinv route11r58057 (by decide +kernel)

/-- Row (2,11), `t = 58228 + 177147z`: buyer `68688637714 + 208971104256z`. -/
def route11r58228 : Chain :=
  ⟨⟨68688637714, 208971104256⟩, 17,
    [⟨⟨25411542715, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9529328539, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨14293992907, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨6352885684, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r58228_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68688637714 208971104256 :=
  path (face J) hinv route11r58228 (by decide +kernel)

/-- Row (2,11), `t = 58281 + 177147z`: buyer `68751159058 + 208971104256z`. -/
def route11r58281 : Chain :=
  ⟨⟨68751159058, 208971104256⟩, 17,
    [⟨⟨36214602283, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2384500564, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨12717336340, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨48286136404, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨54321903451, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r58281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68751159058 208971104256 :=
  path (face J) hinv route11r58281 (by decide +kernel)

/-- Row (2,11), `t = 58484 + 177147z`: buyer `68990627602 + 208971104256z`. -/
def route11r58484 : Chain :=
  ⟨⟨68990627602, 208971104256⟩, 17,
    [⟨⟨30662501140, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3190408084, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨25523264692, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r58484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68990627602 208971104256 :=
  path (face J) hinv route11r58484 (by decide +kernel)

/-- Row (2,11), `t = 58521 + 177147z`: buyer `69034274578 + 208971104256z`. -/
def route11r58521 : Chain :=
  ⟨⟨69034274578, 208971104256⟩, 17,
    [⟨⟨64646636635, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨13636399915, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨19975195, 60466176⟩, true, 10, 10⟩,
     ⟨⟨51078824011, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r58521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69034274578 208971104256 :=
  path (face J) hinv route11r58521 (by decide +kernel)

/-- Row (2,11), `t = 58525 + 177147z`: buyer `69038993170 + 208971104256z`. -/
def route11r58525 : Chain :=
  ⟨⟨69038993170, 208971104256⟩, 17,
    [⟨⟨51082315282, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨284111083, 859963392⟩, true, 17, 17⟩,
     ⟨⟨38311736491, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r58525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69038993170 208971104256 :=
  path (face J) hinv route11r58525 (by decide +kernel)

/-- Row (2,11), `t = 58535 + 177147z`: buyer `69050789650 + 208971104256z`. -/
def route11r58535 : Chain :=
  ⟨⟨69050789650, 208971104256⟩, 17,
    [⟨⟨5754232468, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨51091043698, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6386380363, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨15344619922, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r58535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69050789650 208971104256 :=
  path (face J) hinv route11r58535 (by decide +kernel)

/-- Row (2,11), `t = 58626 + 177147z`: buyer `69158137618 + 208971104256z`. -/
def route11r58626 : Chain :=
  ⟨⟨69158137618, 208971104256⟩, 17,
    [⟨⟨20491300018, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨19188926578, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨51170470930, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r58626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69158137618 208971104256 :=
  path (face J) hinv route11r58626 (by decide +kernel)

/-- Row (2,11), `t = 58732 + 177147z`: buyer `69283180306 + 208971104256z`. -/
def route11r58732 : Chain :=
  ⟨⟨69283180306, 208971104256⟩, 17,
    [⟨⟨32882446900, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨48659791924, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨25631495371, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12815747668, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r58732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69283180306 208971104256 :=
  path (face J) hinv route11r58732 (by decide +kernel)

/-- Row (2,11), `t = 58883 + 177147z`: buyer `69461307154 + 208971104256z`. -/
def route11r58883 : Chain :=
  ⟨⟨69461307154, 208971104256⟩, 17,
    [⟨⟨5788442260, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨25697393803, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨150570667, 452984832⟩, true, 24, 24⟩,
     ⟨⟨51394787668, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r58883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69461307154 208971104256 :=
  path (face J) hinv route11r58883 (by decide +kernel)

/-- Row (2,11), `t = 58996 + 177147z`: buyer `69594607378 + 208971104256z`. -/
def route11r58996 : Chain :=
  ⟨⟨69594607378, 208971104256⟩, 17,
    [⟨⟨12873354292, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2413753876, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨19310031451, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r58996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69594607378 208971104256 :=
  path (face J) hinv route11r58996 (by decide +kernel)

/-- Row (2,11), `t = 59169 + 177147z`: buyer `69798686482 + 208971104256z`. -/
def route11r59169 : Chain :=
  ⟨⟨69798686482, 208971104256⟩, 17,
    [⟨⟨12255462091, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨10893744082, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨51644416411, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r59169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69798686482 208971104256 :=
  path (face J) hinv route11r59169 (by decide +kernel)

/-- Row (2,11), `t = 59442 + 177147z`: buyer `70120730386 + 208971104256z`. -/
def route11r59442 : Chain :=
  ⟨⟨70120730386, 208971104256⟩, 17,
    [⟨⟨24624015058, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨51882698395, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r59442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70120730386 208971104256 :=
  path (face J) hinv route11r59442 (by decide +kernel)

/-- Row (2,11), `t = 59590 + 177147z`: buyer `70295318290 + 208971104256z`. -/
def route11r59590 : Chain :=
  ⟨⟨70295318290, 208971104256⟩, 17,
    [⟨⟨21942510571, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨9752226706, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨43885020178, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨52011876907, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r59590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70295318290 208971104256 :=
  path (face J) hinv route11r59590 (by decide +kernel)

/-- Row (2,11), `t = 59617 + 177147z`: buyer `70327168786 + 208971104256z`. -/
def route11r59617 : Chain :=
  ⟨⟨70327168786, 208971104256⟩, 17,
    [⟨⟨26372688274, 78364164096⟩, false, 14, 14⟩,
     ⟨⟨52035443218, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1829371051, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨12348254674, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨39026582443, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r59617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70327168786 208971104256 :=
  path (face J) hinv route11r59617 (by decide +kernel)

/-- Row (2,11), `t = 59795 + 177147z`: buyer `70537146130 + 208971104256z`. -/
def route11r59795 : Chain :=
  ⟨⟨70537146130, 208971104256⟩, 17,
    [⟨⟨22017996523, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8817143284, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨52190806708, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9785776267, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨435414475, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨15674921362, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r59795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70537146130 208971104256 :=
  path (face J) hinv route11r59795 (by decide +kernel)

/-- Row (2,11), `t = 59952 + 177147z`: buyer `70722350866 + 208971104256z`. -/
def route11r59952 : Chain :=
  ⟨⟨70722350866, 208971104256⟩, 17,
    [⟨⟨59671983538, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨33113711602, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨44151614740, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨2395378, 7077888⟩, true, 18, 18⟩,
     ⟨⟨52327840564, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r59952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70722350866 208971104256 :=
  path (face J) hinv route11r59952 (by decide +kernel)

/-- Row (2,11), `t = 59984 + 177147z`: buyer `70760099602 + 208971104256z`. -/
def route11r59984 : Chain :=
  ⟨⟨70760099602, 208971104256⟩, 17,
    [⟨⟨29450121202, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13088942740, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨58900242196, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨15724466578, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r59984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70760099602 208971104256 :=
  path (face J) hinv route11r59984 (by decide +kernel)

/-- Row (2,11), `t = 59993 + 177147z`: buyer `70770716434 + 208971104256z`. -/
def route11r59993 : Chain :=
  ⟨⟨70770716434, 208971104256⟩, 17,
    [⟨⟨5897559700, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨13090906612, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨44181809812, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨388316683, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨15726825874, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r59993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70770716434 208971104256 :=
  path (face J) hinv route11r59993 (by decide +kernel)

/-- Row (2,11), `t = 60065 + 177147z`: buyer `70855651090 + 208971104256z`. -/
def route11r60065 : Chain :=
  ⟨⟨70855651090, 208971104256⟩, 17,
    [⟨⟨58979778868, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨29489889556, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨921559051, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨13106617291, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15745700242, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r60065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70855651090 208971104256 :=
  path (face J) hinv route11r60065 (by decide +kernel)

/-- Row (2,11), `t = 60076 + 177147z`: buyer `70868627218 + 208971104256z`. -/
def route11r60076 : Chain :=
  ⟨⟨70868627218, 208971104256⟩, 17,
    [⟨⟨55994964715, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨26218035595, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨58990580596, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨26218035604, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r60076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70868627218 208971104256 :=
  path (face J) hinv route11r60076 (by decide +kernel)

/-- Row (2,11), `t = 60166 + 177147z`: buyer `70974795538 + 208971104256z`. -/
def route11r60166 : Chain :=
  ⟨⟨70974795538, 208971104256⟩, 17,
    [⟨⟨29539476946, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨52514625691, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨49847867371, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r60166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70974795538 208971104256 :=
  path (face J) hinv route11r60166 (by decide +kernel)

/-- Row (2,11), `t = 60172 + 177147z`: buyer `70981873426 + 208971104256z`. -/
def route11r60172 : Chain :=
  ⟨⟨70981873426, 208971104256⟩, 17,
    [⟨⟨59890955698, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨19694948500, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6564982834, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r60172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70981873426 208971104256 :=
  path (face J) hinv route11r60172 (by decide +kernel)

/-- Row (2,11), `t = 60186 + 177147z`: buyer `70998388498 + 208971104256z`. -/
def route11r60186 : Chain :=
  ⟨⟨70998388498, 208971104256⟩, 17,
    [⟨⟨52532082235, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨16621479154, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r60186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70998388498 208971104256 :=
  path (face J) hinv route11r60186 (by decide +kernel)

/-- Row (2,11), `t = 60225 + 177147z`: buyer `71044394770 + 208971104256z`. -/
def route11r60225 : Chain :=
  ⟨⟨71044394770, 208971104256⟩, 17,
    [⟨⟨59943708082, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨12474187282, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4158062443, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4158062452, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨52566122548, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r60225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71044394770 208971104256 :=
  path (face J) hinv route11r60225 (by decide +kernel)

/-- Row (2,11), `t = 60468 + 177147z`: buyer `71331049234 + 208971104256z`. -/
def route11r60468 : Chain :=
  ⟨⟨71331049234, 208971104256⟩, 17,
    [⟨⟨37573556779, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨5566452859, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨13194554923, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨50098075732, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨56360335195, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r60468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71331049234 208971104256 :=
  path (face J) hinv route11r60468 (by decide +kernel)

/-- Row (2,11), `t = 60479 + 177147z`: buyer `71344025362 + 208971104256z`. -/
def route11r60479 : Chain :=
  ⟨⟨71344025362, 208971104256⟩, 17,
    [⟨⟨52787820763, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨26393910292, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1391866363, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨15854227858, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r60479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71344025362 208971104256 :=
  path (face J) hinv route11r60479 (by decide +kernel)

/-- Row (2,11), `t = 60523 + 177147z`: buyer `71395929874 + 208971104256z`. -/
def route11r60523 : Chain :=
  ⟨⟨71395929874, 208971104256⟩, 17,
    [⟨⟨60240315826, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨22286063764, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨13206556306, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r60523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71395929874 208971104256 :=
  path (face J) hinv route11r60523 (by decide +kernel)

/-- Row (2,11), `t = 60534 + 177147z`: buyer `71408906002 + 208971104256z`. -/
def route11r60534 : Chain :=
  ⟨⟨71408906002, 208971104256⟩, 17,
    [⟨⟨60251264434, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨29720152306, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨52835826331, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r60534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71408906002 208971104256 :=
  path (face J) hinv route11r60534 (by decide +kernel)

/-- Row (2,11), `t = 60538 + 177147z`: buyer `71413624594 + 208971104256z`. -/
def route11r60538 : Chain :=
  ⟨⟨71413624594, 208971104256⟩, 17,
    [⟨⟨60255245746, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨37617053275, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨29722116187, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨66874761460, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨3302457355, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨19814744116, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r60538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71413624594 208971104256 :=
  path (face J) hinv route11r60538 (by decide +kernel)

/-- Row (2,11), `t = 60616 + 177147z`: buyer `71505637138 + 208971104256z`. -/
def route11r60616 : Chain :=
  ⟨⟨71505637138, 208971104256⟩, 17,
    [⟨⟨26453699083, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4708190098, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨21186855442, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨37665520795, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r60616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71505637138 208971104256 :=
  path (face J) hinv route11r60616 (by decide +kernel)

/-- Row (2,11), `t = 60748 + 177147z`: buyer `71661350674 + 208971104256z`. -/
def route11r60748 : Chain :=
  ⟨⟨71661350674, 208971104256⟩, 17,
    [⟨⟨60464264626, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨53022611467, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1242717490, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨53022611476, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r60748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71661350674 208971104256 :=
  path (face J) hinv route11r60748 (by decide +kernel)

/-- Row (2,11), `t = 60771 + 177147z`: buyer `71688482578 + 208971104256z`. -/
def route11r60771 : Chain :=
  ⟨⟨71688482578, 208971104256⟩, 17,
    [⟨⟨18880917211, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨14160687922, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3982693483, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨7459127803, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨53042686516, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r60771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71688482578 208971104256 :=
  path (face J) hinv route11r60771 (by decide +kernel)

/-- Row (2,11), `t = 60807 + 177147z`: buyer `71730949906 + 208971104256z`. -/
def route11r60807 : Chain :=
  ⟨⟨71730949906, 208971104256⟩, 17,
    [⟨⟨16792979572, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2798829874, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨53074108315, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r60807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71730949906 208971104256 :=
  path (face J) hinv route11r60807 (by decide +kernel)

/-- Row (2,11), `t = 60919 + 177147z`: buyer `71863070482 + 208971104256z`. -/
def route11r60919 : Chain :=
  ⟨⟨71863070482, 208971104256⟩, 17,
    [⟨⟨60634465714, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨53171865019, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨44863761115, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r60919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71863070482 208971104256 :=
  path (face J) hinv route11r60919 (by decide +kernel)

/-- Row (2,11), `t = 61053 + 177147z`: buyer `72021143314 + 208971104256z`. -/
def route11r61053 : Chain :=
  ⟨⟨72021143314, 208971104256⟩, 17,
    [⟨⟨26644411954, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18968531572, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r61053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72021143314 208971104256 :=
  path (face J) hinv route11r61053 (by decide +kernel)

/-- Row (2,11), `t = 61080 + 177147z`: buyer `72052993810 + 208971104256z`. -/
def route11r61080 : Chain :=
  ⟨⟨72052993810, 208971104256⟩, 17,
    [⟨⟨53312390299, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r61080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72052993810 208971104256 :=
  path (face J) hinv route11r61080 (by decide +kernel)

/-- Row (2,11), `t = 61108 + 177147z`: buyer `72086023954 + 208971104256z`. -/
def route11r61108 : Chain :=
  ⟨⟨72086023954, 208971104256⟩, 17,
    [⟨⟨18985619467, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨26668414738, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r61108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72086023954 208971104256 :=
  path (face J) hinv route11r61108 (by decide +kernel)

/-- Row (2,11), `t = 61278 + 177147z`: buyer `72286564114 + 208971104256z`. -/
def route11r61278 : Chain :=
  ⟨⟨72286564114, 208971104256⟩, 17,
    [⟨⟨53485210171, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26742605131, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨7521357682, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨57115309915, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r61278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72286564114 208971104256 :=
  path (face J) hinv route11r61278 (by decide +kernel)

/-- Row (2,11), `t = 61353 + 177147z`: buyer `72375037714 + 208971104256z`. -/
def route11r61353 : Chain :=
  ⟨⟨72375037714, 208971104256⟩, 17,
    [⟨⟨53550672283, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r61353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72375037714 208971104256 :=
  path (face J) hinv route11r61353 (by decide +kernel)

/-- Row (2,11), `t = 61483 + 177147z`: buyer `72528391954 + 208971104256z`. -/
def route11r61483 : Chain :=
  ⟨⟨72528391954, 208971104256⟩, 17,
    [⟨⟨61195830706, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨45279118027, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨4775531986, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨6708017458, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨45279118036, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r61483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72528391954 208971104256 :=
  path (face J) hinv route11r61483 (by decide +kernel)

/-- Row (2,11), `t = 61521 + 177147z`: buyer `72573218578 + 208971104256z`. -/
def route11r61521 : Chain :=
  ⟨⟨72573218578, 208971104256⟩, 17,
    [⟨⟨61233653170, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨53697307339, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12742622740, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨40272980500, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨57341802331, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r61521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72573218578 208971104256 :=
  path (face J) hinv route11r61521 (by decide +kernel)

/-- Row (2,11), `t = 61536 + 177147z`: buyer `72590913298 + 208971104256z`. -/
def route11r61536 : Chain :=
  ⟨⟨72590913298, 208971104256⟩, 17,
    [⟨⟨20141399899, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨3402699058, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨13427599924, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11329537492, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨45318149803, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r61536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72590913298 208971104256 :=
  path (face J) hinv route11r61536 (by decide +kernel)

/-- Row (2,11), `t = 61561 + 177147z`: buyer `72620404498 + 208971104256z`. -/
def route11r61561 : Chain :=
  ⟨⟨72620404498, 208971104256⟩, 17,
    [⟨⟨26866110196, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10074791314, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨22668280507, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r61561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72620404498 208971104256 :=
  path (face J) hinv route11r61561 (by decide +kernel)

/-- Row (2,11), `t = 61615 + 177147z`: buyer `72684105490 + 208971104256z`. -/
def route11r61615 : Chain :=
  ⟨⟨72684105490, 208971104256⟩, 17,
    [⟨⟨22688164594, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨3407067442, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨20167257394, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨13444838155, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13444838290, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r61615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72684105490 208971104256 :=
  path (face J) hinv route11r61615 (by decide +kernel)

/-- Row (2,11), `t = 61810 + 177147z`: buyer `72914136850 + 208971104256z`. -/
def route11r61810 : Chain :=
  ⟨⟨72914136850, 208971104256⟩, 17,
    [⟨⟨61521302962, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨20231082964, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13487388715, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6743694322, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r61810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72914136850 208971104256 :=
  path (face J) hinv route11r61810 (by decide +kernel)

/-- Row (2,11), `t = 62007 + 177147z`: buyer `73146527506 + 208971104256z`. -/
def route11r62007 : Chain :=
  ⟨⟨73146527506, 208971104256⟩, 17,
    [⟨⟨27060750811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1354565323, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨16254783883, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨45665017003, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨57794787163, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r62007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73146527506 208971104256 :=
  path (face J) hinv route11r62007 (by decide +kernel)

/-- Row (2,11), `t = 62070 + 177147z`: buyer `73220845330 + 208971104256z`. -/
def route11r62070 : Chain :=
  ⟨⟨73220845330, 208971104256⟩, 17,
    [⟨⟨27088244884, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45711413362, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨60948551026, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r62070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73220845330 208971104256 :=
  path (face J) hinv route11r62070 (by decide +kernel)

/-- Row (2,11), `t = 62136 + 177147z`: buyer `73298702098 + 208971104256z`. -/
def route11r62136 : Chain :=
  ⟨⟨73298702098, 208971104256⟩, 17,
    [⟨⟨21718133938, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨5720002354, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1608750667, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨54234096436, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r62136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73298702098 208971104256 :=
  path (face J) hinv route11r62136 (by decide +kernel)

/-- Row (2,11), `t = 62200 + 177147z`: buyer `73374199570 + 208971104256z`. -/
def route11r62200 : Chain :=
  ⟨⟨73374199570, 208971104256⟩, 17,
    [⟨⟨43481007154, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨43481007316, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨7634525275, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨27144978706, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r62200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73374199570 208971104256 :=
  path (face J) hinv route11r62200 (by decide +kernel)

/-- Row (2,11), `t = 62250 + 177147z`: buyer `73433181970 + 208971104256z`. -/
def route11r62250 : Chain :=
  ⟨⟨73433181970, 208971104256⟩, 17,
    [⟨⟨61959247282, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨13583399698, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12893617684, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨61125298651, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r62250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73433181970 208971104256 :=
  path (face J) hinv route11r62250 (by decide +kernel)

/-- Row (2,11), `t = 62332 + 177147z`: buyer `73529913106 + 208971104256z`. -/
def route11r62332 : Chain :=
  ⟨⟨73529913106, 208971104256⟩, 17,
    [⟨⟨8607068011, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3227650507, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1613825227, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨27202585339, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r62332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73529913106 208971104256 :=
  path (face J) hinv route11r62332 (by decide +kernel)

/-- Row (2,11), `t = 62353 + 177147z`: buyer `73554685714 + 208971104256z`. -/
def route11r62353 : Chain :=
  ⟨⟨73554685714, 208971104256⟩, 17,
    [⟨⟨20408812507, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨27211750075, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨40817625076, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨3826652347, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨51659806699, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r62353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73554685714 208971104256 :=
  path (face J) hinv route11r62353 (by decide +kernel)

/-- Row (2,11), `t = 62356 + 177147z`: buyer `73558224658 + 208971104256z`. -/
def route11r62356 : Chain :=
  ⟨⟨73558224658, 208971104256⟩, 17,
    [⟨⟨21795029515, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨45922037554, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨15307345684, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨54426118546, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r62356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73558224658 208971104256 :=
  path (face J) hinv route11r62356 (by decide +kernel)

/-- Row (2,11), `t = 62473 + 177147z`: buyer `73696243474 + 208971104256z`. -/
def route11r62473 : Chain :=
  ⟨⟨73696243474, 208971104256⟩, 17,
    [⟨⟨14557282651, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3454511410, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2875512619, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨58229133076, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨27264119698, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r62473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73696243474 208971104256 :=
  path (face J) hinv route11r62473 (by decide +kernel)

/-- Row (2,11), `t = 62547 + 177147z`: buyer `73783537426 + 208971104256z`. -/
def route11r62547 : Chain :=
  ⟨⟨73783537426, 208971104256⟩, 17,
    [⟨⟨54592828651, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r62547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73783537426 208971104256 :=
  path (face J) hinv route11r62547 (by decide +kernel)

/-- Row (2,11), `t = 62668 + 177147z`: buyer `73926274834 + 208971104256z`. -/
def route11r62668 : Chain :=
  ⟨⟨73926274834, 208971104256⟩, 17,
    [⟨⟨69227714098, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨25960392820, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨2738010187, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨27349220404, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨46151809435, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r62668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73926274834 208971104256 :=
  path (face J) hinv route11r62668 (by decide +kernel)

/-- Row (2,11), `t = 62746 + 177147z`: buyer `74018287378 + 208971104256z`. -/
def route11r62746 : Chain :=
  ⟨⟨74018287378, 208971104256⟩, 17,
    [⟨⟨29241792523, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨51985408987, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨27383260690, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r62746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74018287378 208971104256 :=
  path (face J) hinv route11r62746 (by decide +kernel)

/-- Row (2,11), `t = 62902 + 177147z`: buyer `74202312466 + 208971104256z`. -/
def route11r62902 : Chain :=
  ⟨⟨74202312466, 208971104256⟩, 17,
    [⟨⟨9771497938, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨54902682514, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r62902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74202312466 208971104256 :=
  path (face J) hinv route11r62902 (by decide +kernel)

/-- Row (2,11), `t = 63024 + 177147z`: buyer `74346229522 + 208971104256z`. -/
def route11r63024 : Chain :=
  ⟨⟨74346229522, 208971104256⟩, 17,
    [⟨⟨30942656722, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨55009167499, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r63024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74346229522 208971104256 :=
  path (face J) hinv route11r63024 (by decide +kernel)

/-- Row (2,11), `t = 63033 + 177147z`: buyer `74356846354 + 208971104256z`. -/
def route11r63033 : Chain :=
  ⟨⟨74356846354, 208971104256⟩, 17,
    [⟨⟨8703864955, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨14687772148, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨27508511476, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r63033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74356846354 208971104256 :=
  path (face J) hinv route11r63033 (by decide +kernel)

/-- Row (2,11), `t = 63105 + 177147z`: buyer `74441781010 + 208971104256z`. -/
def route11r63105 : Chain :=
  ⟨⟨74441781010, 208971104256⟩, 17,
    [⟨⟨35330767156, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨19606065778, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨27539933275, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r63105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74441781010 208971104256 :=
  path (face J) hinv route11r63105 (by decide +kernel)

/-- Row (2,11), `t = 63151 + 177147z`: buyer `74496044818 + 208971104256z`. -/
def route11r63151 : Chain :=
  ⟨⟨74496044818, 208971104256⟩, 17,
    [⟨⟨62856037810, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨23253757012, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨968906539, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨4905089371, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨27560008315, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r63151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74496044818 208971104256 :=
  path (face J) hinv route11r63151 (by decide +kernel)

/-- Row (2,11), `t = 63159 + 177147z`: buyer `74505482002 + 208971104256z`. -/
def route11r63159 : Chain :=
  ⟨⟨74505482002, 208971104256⟩, 17,
    [⟨⟨62864000434, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨55126999243, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨646019506, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨55126999252, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r63159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74505482002 208971104256 :=
  path (face J) hinv route11r63159 (by decide +kernel)

/-- Row (2,11), `t = 63218 + 177147z`: buyer `74575081234 + 208971104256z`. -/
def route11r63218 : Chain :=
  ⟨⟨74575081234, 208971104256⟩, 17,
    [⟨⟨66288961099, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨55178496091, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r63218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74575081234 208971104256 :=
  path (face J) hinv route11r63218 (by decide +kernel)

/-- Row (2,11), `t = 63250 + 177147z`: buyer `74612829970 + 208971104256z`. -/
def route11r63250 : Chain :=
  ⟨⟨74612829970, 208971104256⟩, 17,
    [⟨⟨62954575282, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨8733829204, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13801606642, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨62107229899, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r63250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74612829970 208971104256 :=
  path (face J) hinv route11r63250 (by decide +kernel)

/-- Row (2,11), `t = 63366 + 177147z`: buyer `74749669138 + 208971104256z`. -/
def route11r63366 : Chain :=
  ⟨⟨74749669138, 208971104256⟩, 17,
    [⟨⟨5185094491, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨20740377970, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1845670843, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨55307674603, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r63366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74749669138 208971104256 :=
  path (face J) hinv route11r63366 (by decide +kernel)

/-- Row (2,11), `t = 63424 + 177147z`: buyer `74818088722 + 208971104256z`. -/
def route11r63424 : Chain :=
  ⟨⟨74818088722, 208971104256⟩, 17,
    [⟨⟨11677141108, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨35031423538, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨27679149307, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r63424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74818088722 208971104256 :=
  path (face J) hinv route11r63424 (by decide +kernel)

/-- Row (2,11), `t = 63526 + 177147z`: buyer `74938412818 + 208971104256z`. -/
def route11r63526 : Chain :=
  ⟨⟨74938412818, 208971104256⟩, 17,
    [⟨⟨17543880811, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨33305961259, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨26315821243, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨13861831762, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r63526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74938412818 208971104256 :=
  path (face J) hinv route11r63526 (by decide +kernel)

/-- Row (2,11), `t = 63721 + 177147z`: buyer `75168444178 + 208971104256z`. -/
def route11r63721 : Chain :=
  ⟨⟨75168444178, 208971104256⟩, 17,
    [⟨⟨59392350955, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨13198300210, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨6952191058, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r63721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75168444178 208971104256 :=
  path (face J) hinv route11r63721 (by decide +kernel)

/-- Row (2,11), `t = 63843 + 177147z`: buyer `75312361234 + 208971104256z`. -/
def route11r63843 : Chain :=
  ⟨⟨75312361234, 208971104256⟩, 17,
    [⟨⟨5224126258, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨70525704916, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨55724013451, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r63843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75312361234 208971104256 :=
  path (face J) hinv route11r63843 (by decide +kernel)

/-- Row (2,11), `t = 63852 + 177147z`: buyer `75322978066 + 208971104256z`. -/
def route11r63852 : Chain :=
  ⟨⟨75322978066, 208971104256⟩, 17,
    [⟨⟨19838150587, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨17633911627, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨41798901682, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨27865934452, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r63852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75322978066 208971104256 :=
  path (face J) hinv route11r63852 (by decide +kernel)

/-- Row (2,11), `t = 63866 + 177147z`: buyer `75339493138 + 208971104256z`. -/
def route11r63866 : Chain :=
  ⟨⟨75339493138, 208971104256⟩, 17,
    [⟨⟨66968438347, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨55744088491, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r63866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75339493138 208971104256 :=
  path (face J) hinv route11r63866 (by decide +kernel)

/-- Row (2,11), `t = 63925 + 177147z`: buyer `75409092370 + 208971104256z`. -/
def route11r63925 : Chain :=
  ⟨⟨75409092370, 208971104256⟩, 17,
    [⟨⟨59582492731, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨13948896331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6974448139, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6620276971, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨55795585330, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r63925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75409092370 208971104256 :=
  path (face J) hinv route11r63925 (by decide +kernel)

/-- Row (2,11), `t = 63970 + 177147z`: buyer `75462176530 + 208971104256z`. -/
def route11r63970 : Chain :=
  ⟨⟨75462176530, 208971104256⟩, 17,
    [⟨⟨6979357819, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨828117163, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨27917431291, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r63970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75462176530 208971104256 :=
  path (face J) hinv route11r63970 (by decide +kernel)

/-- Row (2,11), `t = 63978 + 177147z`: buyer `75471613714 + 208971104256z`. -/
def route11r63978 : Chain :=
  ⟨⟨75471613714, 208971104256⟩, 17,
    [⟨⟨3726993268, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨55841845204, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r63978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75471613714 208971104256 :=
  path (face J) hinv route11r63978 (by decide +kernel)

/-- Row (2,11), `t = 64243 + 177147z`: buyer `75784220434 + 208971104256z`. -/
def route11r64243 : Chain :=
  ⟨⟨75784220434, 208971104256⟩, 17,
    [⟨⟨14969722546, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨23655857851, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨26612840107, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨28036572283, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r64243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75784220434 208971104256 :=
  path (face J) hinv route11r64243 (by decide +kernel)

/-- Row (2,11), `t = 64567 + 177147z`: buyer `76166426386 + 208971104256z`. -/
def route11r64567 : Chain :=
  ⟨⟨76166426386, 208971104256⟩, 17,
    [⟨⟨15045220018, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨56355940747, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨71325487531, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r64567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76166426386 208971104256 :=
  path (face J) hinv route11r64567 (by decide +kernel)

/-- Row (2,11), `t = 64609 + 177147z`: buyer `76215971602 + 208971104256z`. -/
def route11r64609 : Chain :=
  ⟨⟨76215971602, 208971104256⟩, 17,
    [⟨⟨30110013451, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨3524537467, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨881134354, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5018335579, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨14098149883, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r64609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76215971602 208971104256 :=
  path (face J) hinv route11r64609 (by decide +kernel)

/-- Row (2,11), `t = 64884 + 177147z`: buyer `76540374802 + 208971104256z`. -/
def route11r64884 : Chain :=
  ⟨⟨76540374802, 208971104256⟩, 17,
    [⟨⟨53756751538, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨28316313586, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r64884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76540374802 208971104256 :=
  path (face J) hinv route11r64884 (by decide +kernel)

/-- Row (2,11), `t = 64941 + 177147z`: buyer `76607614738 + 208971104256z`. -/
def route11r64941 : Chain :=
  ⟨⟨76607614738, 208971104256⟩, 17,
    [⟨⟨28341189163, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨31883837995, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨53803976500, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨20176491124, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r64941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76607614738 208971104256 :=
  path (face J) hinv route11r64941 (by decide +kernel)

/-- Row (2,11), `t = 65004 + 177147z`: buyer `76681932562 + 208971104256z`. -/
def route11r65004 : Chain :=
  ⟨⟨76681932562, 208971104256⟩, 17,
    [⟨⟨56737366507, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨60588193627, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r65004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76681932562 208971104256 :=
  path (face J) hinv route11r65004 (by decide +kernel)

/-- Row (2,11), `t = 65039 + 177147z`: buyer `76723220242 + 208971104256z`. -/
def route11r65039 : Chain :=
  ⟨⟨76723220242, 208971104256⟩, 17,
    [⟨⟨6393601684, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨63863904916, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨19180805131, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨31931952571, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨28383957739, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35923446514, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r65039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76723220242 208971104256 :=
  path (face J) hinv route11r65039 (by decide +kernel)

/-- Row (2,11), `t = 65059 + 177147z`: buyer `76746813202 + 208971104256z`. -/
def route11r65059 : Chain :=
  ⟨⟨76746813202, 208971104256⟩, 17,
    [⟨⟨60639457339, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨28392686011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23956328827, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r65059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76746813202 208971104256 :=
  path (face J) hinv route11r65059 (by decide +kernel)

/-- Row (2,11), `t = 65155 + 177147z`: buyer `76860059410 + 208971104256z`. -/
def route11r65155 : Chain :=
  ⟨⟨76860059410, 208971104256⟩, 17,
    [⟨⟨63977808907, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨14217290875, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r65155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76860059410 208971104256 :=
  path (face J) hinv route11r65155 (by decide +kernel)

/-- Row (2,11), `t = 65157 + 177147z`: buyer `76862418706 + 208971104256z`. -/
def route11r65157 : Chain :=
  ⟨⟨76862418706, 208971104256⟩, 17,
    [⟨⟨17994311092, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨28435454578, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r65157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76862418706 208971104256 :=
  path (face J) hinv route11r65157 (by decide +kernel)

/-- Row (2,11), `t = 65266 + 177147z`: buyer `76991000338 + 208971104256z`. -/
def route11r65266 : Chain :=
  ⟨⟨76991000338, 208971104256⟩, 17,
    [⟨⟨27036620146, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨28483023691, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r65266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76991000338 208971104256 :=
  path (face J) hinv route11r65266 (by decide +kernel)

/-- Row (2,11), `t = 65563 + 177147z`: buyer `77341355794 + 208971104256z`. -/
def route11r65563 : Chain :=
  ⟨⟨77341355794, 208971104256⟩, 17,
    [⟨⟨48283827643, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨10729739476, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨36212870962, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨57225277234, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r65563_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77341355794 208971104256 :=
  path (face J) hinv route11r65563 (by decide +kernel)

/-- Row (2,11), `t = 65629 + 177147z`: buyer `77419212562 + 208971104256z`. -/
def route11r65629 : Chain :=
  ⟨⟨77419212562, 208971104256⟩, 17,
    [⟨⟨45878051890, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨57282883867, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r65629_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77419212562 208971104256 :=
  path (face J) hinv route11r65629 (by decide +kernel)

/-- Row (2,11), `t = 65806 + 177147z`: buyer `77628010258 + 208971104256z`. -/
def route11r65806 : Chain :=
  ⟨⟨77628010258, 208971104256⟩, 17,
    [⟨⟨65498633650, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨28718687188, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32308523092, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r65806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77628010258 208971104256 :=
  path (face J) hinv route11r65806 (by decide +kernel)

/-- Row (2,11), `t = 65866 + 177147z`: buyer `77698789138 + 208971104256z`. -/
def route11r65866 : Chain :=
  ⟨⟨77698789138, 208971104256⟩, 17,
    [⟨⟨65558353330, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨23021863444, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨4547528587, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨284220532, 764411904⟩, true, 20, 20⟩,
     ⟨⟨57489744052, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r65866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77698789138 208971104256 :=
  path (face J) hinv route11r65866 (by decide +kernel)

/-- Row (2,11), `t = 65913 + 177147z`: buyer `77754232594 + 208971104256z`. -/
def route11r65913 : Chain :=
  ⟨⟨77754232594, 208971104256⟩, 17,
    [⟨⟨14382691732, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8090264116, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨20478481012, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r65913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77754232594 208971104256 :=
  path (face J) hinv route11r65913 (by decide +kernel)

/-- Row (2,11), `t = 65925 + 177147z`: buyer `77768388370 + 208971104256z`. -/
def route11r65925 : Chain :=
  ⟨⟨77768388370, 208971104256⟩, 17,
    [⟨⟨18206408251, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨57541240891, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r65925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77768388370 208971104256 :=
  path (face J) hinv route11r65925 (by decide +kernel)

/-- Row (2,11), `t = 65940 + 177147z`: buyer `77786083090 + 208971104256z`. -/
def route11r65940 : Chain :=
  ⟨⟨77786083090, 208971104256⟩, 17,
    [⟨⟨40973739211, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3646222642, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨57554333227, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨57554332948, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨43165749979, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r65940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77786083090 208971104256 :=
  path (face J) hinv route11r65940 (by decide +kernel)

/-- Row (2,11), `t = 66085 + 177147z`: buyer `77957132050 + 208971104256z`. -/
def route11r66085 : Chain :=
  ⟨⟨77957132050, 208971104256⟩, 17,
    [⟨⟨20531919538, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6843973195, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨570331099, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨32445502507, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨28840446667, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r66085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77957132050 208971104256 :=
  path (face J) hinv route11r66085 (by decide +kernel)

/-- Row (2,11), `t = 66175 + 177147z`: buyer `78063300370 + 208971104256z`. -/
def route11r66175 : Chain :=
  ⟨⟨78063300370, 208971104256⟩, 17,
    [⟨⟨65865909682, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨10279940788, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨54826350868, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨57759447835, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r66175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78063300370 208971104256 :=
  path (face J) hinv route11r66175 (by decide +kernel)

/-- Row (2,11), `t = 66412 + 177147z`: buyer `78342876946 + 208971104256z`. -/
def route11r66412 : Chain :=
  ⟨⟨78342876946, 208971104256⟩, 17,
    [⟨⟨46425408562, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨3438919090, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨57966308020, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r66412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78342876946 208971104256 :=
  path (face J) hinv route11r66412 (by decide +kernel)

/-- Row (2,11), `t = 66462 + 177147z`: buyer `78401859346 + 208971104256z`. -/
def route11r66462 : Chain :=
  ⟨⟨78401859346, 208971104256⟩, 17,
    [⟨⟨66151568818, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨24472947403, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨27532065556, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨14502487348, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨61947148123, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r66462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78401859346 208971104256 :=
  path (face J) hinv route11r66462 (by decide +kernel)

/-- Row (2,11), `t = 66654 + 177147z`: buyer `78628351762 + 208971104256z`. -/
def route11r66654 : Chain :=
  ⟨⟨78628351762, 208971104256⟩, 17,
    [⟨⟨66342671794, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨29088766162, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨73630939348, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨1941440788, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨49087292914, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r66654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78628351762 208971104256 :=
  path (face J) hinv route11r66654 (by decide +kernel)

/-- Row (2,11), `t = 66721 + 177147z`: buyer `78707388178 + 208971104256z`. -/
def route11r66721 : Chain :=
  ⟨⟨78707388178, 208971104256⟩, 17,
    [⟨⟨10364758930, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨58236011803, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r66721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78707388178 208971104256 :=
  path (face J) hinv route11r66721 (by decide +kernel)

/-- Row (2,11), `t = 66747 + 177147z`: buyer `78738059026 + 208971104256z`. -/
def route11r66747 : Chain :=
  ⟨⟨78738059026, 208971104256⟩, 17,
    [⟨⟨41475191563, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨14564676340, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1296099739, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨18433418482, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r66747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78738059026 208971104256 :=
  path (face J) hinv route11r66747 (by decide +kernel)

/-- Row (2,11), `t = 66892 + 177147z`: buyer `78909107986 + 208971104256z`. -/
def route11r66892 : Chain :=
  ⟨⟨78909107986, 208971104256⟩, 17,
    [⟨⟨23380476427, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨3698864434, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3896746066, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨11690238196, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨58385265355, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨18473462866, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r66892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78909107986 208971104256 :=
  path (face J) hinv route11r66892 (by decide +kernel)

/-- Row (2,11), `t = 66904 + 177147z`: buyer `78923263762 + 208971104256z`. -/
def route11r66904 : Chain :=
  ⟨⟨78923263762, 208971104256⟩, 17,
    [⟨⟨66591503794, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨4105950418, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨29197869643, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r66904_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78923263762 208971104256 :=
  path (face J) hinv route11r66904 (by decide +kernel)

/-- Row (2,11), `t = 66958 + 177147z`: buyer `78986964754 + 208971104256z`. -/
def route11r66958 : Chain :=
  ⟨⟨78986964754, 208971104256⟩, 17,
    [⟨⟨66645251506, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨58442871979, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1027316107, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨58442871988, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r66958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78986964754 208971104256 :=
  path (face J) hinv route11r66958 (by decide +kernel)

/-- Row (2,11), `t = 66976 + 177147z`: buyer `79008198418 + 208971104256z`. -/
def route11r66976 : Chain :=
  ⟨⟨79008198418, 208971104256⟩, 17,
    [⟨⟨62426230804, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨24662214667, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨21921968980, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨29229291442, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r66976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79008198418 208971104256 :=
  path (face J) hinv route11r66976 (by decide +kernel)

/-- Row (2,11), `t = 67082 + 177147z`: buyer `79133241106 + 208971104256z`. -/
def route11r67082 : Chain :=
  ⟨⟨79133241106, 208971104256⟩, 17,
    [⟨⟨20841676660, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨14637775636, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29275551316, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r67082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79133241106 208971104256 :=
  path (face J) hinv route11r67082 (by decide +kernel)

/-- Row (2,11), `t = 67219 + 177147z`: buyer `79294852882 + 208971104256z`. -/
def route11r67219 : Chain :=
  ⟨⟨79294852882, 208971104256⟩, 17,
    [⟨⟨6961413691, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨14667670027, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨55691309620, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨11000752507, 28991029248⟩, false, 30, 30⟩], 17⟩

theorem row11r67219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79294852882 208971104256 :=
  path (face J) hinv route11r67219 (by decide +kernel)

/-- Row (2,11), `t = 67387 + 177147z`: buyer `79493033746 + 208971104256z`. -/
def route11r67387 : Chain :=
  ⟨⟨79493033746, 208971104256⟩, 17,
    [⟨⟨16542369874, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨29408657554, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨49627109620, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r67387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79493033746 208971104256 :=
  path (face J) hinv route11r67387 (by decide +kernel)

/-- Row (2,11), `t = 67398 + 177147z`: buyer `79506009874 + 208971104256z`. -/
def route11r67398 : Chain :=
  ⟨⟨79506009874, 208971104256⟩, 17,
    [⟨⟨37226407915, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1838341099, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨29413458091, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨44120187154, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r67398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79506009874 208971104256 :=
  path (face J) hinv route11r67398 (by decide +kernel)

/-- Row (2,11), `t = 67754 + 177147z`: buyer `79925964562 + 208971104256z`. -/
def route11r67754 : Chain :=
  ⟨⟨79925964562, 208971104256⟩, 17,
    [⟨⟨71045301835, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨8316230932, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨59137642900, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r67754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79925964562 208971104256 :=
  path (face J) hinv route11r67754 (by decide +kernel)

/-- Row (2,11), `t = 67892 + 177147z`: buyer `80088755986 + 208971104256z`. -/
def route11r67892 : Chain :=
  ⟨⟨80088755986, 208971104256⟩, 17,
    [⟨⟨24999508027, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨6249877012, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨59258093140, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨28124446546, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r67892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80088755986 208971104256 :=
  path (face J) hinv route11r67892 (by decide +kernel)

/-- Row (2,11), `t = 68164 + 177147z`: buyer `80409620242 + 208971104256z`. -/
def route11r68164 : Chain :=
  ⟨⟨80409620242, 208971104256⟩, 17,
    [⟨⟨67845617074, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14873875570, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29747751211, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨66932440075, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r68164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80409620242 208971104256 :=
  path (face J) hinv route11r68164 (by decide +kernel)

/-- Row (2,11), `t = 68244 + 177147z`: buyer `80503992082 + 208971104256z`. -/
def route11r68244 : Chain :=
  ⟨⟨80503992082, 208971104256⟩, 17,
    [⟨⟨67925243314, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14135131666, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨59565328498, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨63608092507, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r68244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80503992082 208971104256 :=
  path (face J) hinv route11r68244 (by decide +kernel)

/-- Row (2,11), `t = 68284 + 177147z`: buyer `80551178002 + 208971104256z`. -/
def route11r68284 : Chain :=
  ⟨⟨80551178002, 208971104256⟩, 17,
    [⟨⟨14900060395, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5587522651, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨75431555803, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r68284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80551178002 208971104256 :=
  path (face J) hinv route11r68284 (by decide +kernel)

/-- Row (2,11), `t = 68550 + 177147z`: buyer `80864964370 + 208971104256z`. -/
def route11r68550 : Chain :=
  ⟨⟨80864964370, 208971104256⟩, 17,
    [⟨⟨68229813682, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨50483599147, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨23959989460, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨59832413812, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r68550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80864964370 208971104256 :=
  path (face J) hinv route11r68550 (by decide +kernel)

/-- Row (2,11), `t = 68614 + 177147z`: buyer `80940461842 + 208971104256z`. -/
def route11r68614 : Chain :=
  ⟨⟨80940461842, 208971104256⟩, 17,
    [⟨⟨56847073339, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨394771339, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨4210894324, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨29944137394, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r68614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80940461842 208971104256 :=
  path (face J) hinv route11r68614 (by decide +kernel)

/-- Row (2,11), `t = 68734 + 177147z`: buyer `81082019602 + 208971104256z`. -/
def route11r68734 : Chain :=
  ⟨⟨81082019602, 208971104256⟩, 17,
    [⟨⟨10677467602, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨59993014123, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r68734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81082019602 208971104256 :=
  path (face J) hinv route11r68734 (by decide +kernel)

/-- Row (2,11), `t = 68823 + 177147z`: buyer `81187008274 + 208971104256z`. -/
def route11r68823 : Chain :=
  ⟨⟨81187008274, 208971104256⟩, 17,
    [⟨⟨42765173083, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨15017673844, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨60070695796, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r68823_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81187008274 208971104256 :=
  path (face J) hinv route11r68823 (by decide +kernel)

/-- Row (2,11), `t = 68839 + 177147z`: buyer `81205882642 + 208971104256z`. -/
def route11r68839 : Chain :=
  ⟨⟨81205882642, 208971104256⟩, 17,
    [⟨⟨10693778779, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨11265873940, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨8449405588, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨15021165259, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r68839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81205882642 208971104256 :=
  path (face J) hinv route11r68839 (by decide +kernel)

/-- Row (2,11), `t = 68973 + 177147z`: buyer `81363955474 + 208971104256z`. -/
def route11r68973 : Chain :=
  ⟨⟨81363955474, 208971104256⟩, 17,
    [⟨⟨7525202491, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨67726822420, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨18080878987, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨30100809970, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨64287569755, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r68973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81363955474 208971104256 :=
  path (face J) hinv route11r68973 (by decide +kernel)

/-- Row (2,11), `t = 69109 + 177147z`: buyer `81524387602 + 208971104256z`. -/
def route11r69109 : Chain :=
  ⟨⟨81524387602, 208971104256⟩, 17,
    [⟨⟨64414330939, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨14314295764, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨60320324539, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r69109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81524387602 208971104256 :=
  path (face J) hinv route11r69109 (by decide +kernel)

/-- Row (2,11), `t = 69132 + 177147z`: buyer `81551519506 + 208971104256z`. -/
def route11r69132 : Chain :=
  ⟨⟨81551519506, 208971104256⟩, 17,
    [⟨⟨28638119314, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨60340399579, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r69132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81551519506 208971104256 :=
  path (face J) hinv route11r69132 (by decide +kernel)

/-- Row (2,11), `t = 69136 + 177147z`: buyer `81556238098 + 208971104256z`. -/
def route11r69136 : Chain :=
  ⟨⟨81556238098, 208971104256⟩, 17,
    [⟨⟨7542986356, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11314479547, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨50915157940, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r69136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81556238098 208971104256 :=
  path (face J) hinv route11r69136 (by decide +kernel)

/-- Row (2,11), `t = 69163 + 177147z`: buyer `81588088594 + 208971104256z`. -/
def route11r69163 : Chain :=
  ⟨⟨81588088594, 208971104256⟩, 17,
    [⟨⟨68839949746, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨67913389387, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨14325480370, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨7545932155, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r69163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81588088594 208971104256 :=
  path (face J) hinv route11r69163 (by decide +kernel)

/-- Row (2,11), `t = 69227 + 177147z`: buyer `81663586066 + 208971104256z`. -/
def route11r69227 : Chain :=
  ⟨⟨81663586066, 208971104256⟩, 17,
    [⟨⟨6805298836, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨30211659154, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16994058004, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨18147463570, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r69227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81663586066 208971104256 :=
  path (face J) hinv route11r69227 (by decide +kernel)

/-- Row (2,11), `t = 69280 + 177147z`: buyer `81726107410 + 208971104256z`. -/
def route11r69280 : Chain :=
  ⟨⟨81726107410, 208971104256⟩, 17,
    [⟨⟨57398857291, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨12755301643, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨57398857138, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨60469578091, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r69280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81726107410 208971104256 :=
  path (face J) hinv route11r69280 (by decide +kernel)

/-- Row (2,11), `t = 69297 + 177147z`: buyer `81746161426 + 208971104256z`. -/
def route11r69297 : Chain :=
  ⟨⟨81746161426, 208971104256⟩, 17,
    [⟨⟨45363312091, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨17011242091, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨60484416148, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨64589559643, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r69297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81746161426 208971104256 :=
  path (face J) hinv route11r69297 (by decide +kernel)

/-- Row (2,11), `t = 69346 + 177147z`: buyer `81803964178 + 208971104256z`. -/
def route11r69346 : Chain :=
  ⟨⟨81803964178, 208971104256⟩, 17,
    [⟨⟨16158807739, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨22697694388, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨60527184724, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r69346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81803964178 208971104256 :=
  path (face J) hinv route11r69346 (by decide +kernel)

/-- Row (2,11), `t = 69369 + 177147z`: buyer `81831096082 + 208971104256z`. -/
def route11r69369 : Chain :=
  ⟨⟨81831096082, 208971104256⟩, 17,
    [⟨⟨19157531410, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15136814962, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨60547259764, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r69369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81831096082 208971104256 :=
  path (face J) hinv route11r69369 (by decide +kernel)

/-- Row (2,11), `t = 69433 + 177147z`: buyer `81906593554 + 208971104256z`. -/
def route11r69433 : Chain :=
  ⟨⟨81906593554, 208971104256⟩, 17,
    [⟨⟨64716320827, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨12783470779, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨30301559947, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5393026738, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨30301560370, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r69433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81906593554 208971104256 :=
  path (face J) hinv route11r69433 (by decide +kernel)

/-- Row (2,11), `t = 69468 + 177147z`: buyer `81947881234 + 208971104256z`. -/
def route11r69468 : Chain :=
  ⟨⟨81947881234, 208971104256⟩, 17,
    [⟨⟨15158417419, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨599527252, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨15158417428, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨68212878427, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r69468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81947881234 208971104256 :=
  path (face J) hinv route11r69468 (by decide +kernel)

/-- Row (2,11), `t = 69621 + 177147z`: buyer `82128367378 + 208971104256z`. -/
def route11r69621 : Chain :=
  ⟨⟨82128367378, 208971104256⟩, 17,
    [⟨⟨15191803090, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1520895691, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨18250748299, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨38454251563, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨64891549531, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r69621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82128367378 208971104256 :=
  path (face J) hinv route11r69621 (by decide +kernel)

/-- Row (2,11), `t = 69642 + 177147z`: buyer `82153139986 + 208971104256z`. -/
def route11r69642 : Chain :=
  ⟨⟨82153139986, 208971104256⟩, 17,
    [⟨⟨24341671090, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨25643900404, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨15196385458, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3799096363, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨60785541748, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r69642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82153139986 208971104256 :=
  path (face J) hinv route11r69642 (by decide +kernel)

/-- Row (2,11), `t = 69861 + 177147z`: buyer `82411482898 + 208971104256z`. -/
def route11r69861 : Chain :=
  ⟨⟨82411482898, 208971104256⟩, 17,
    [⟨⟨28940109202, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨30488345515, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r69861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82411482898 208971104256 :=
  path (face J) hinv route11r69861 (by decide +kernel)

/-- Row (2,11), `t = 69892 + 177147z`: buyer `82448051986 + 208971104256z`. -/
def route11r69892 : Chain :=
  ⟨⟨82448051986, 208971104256⟩, 17,
    [⟨⟨69565543858, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨61003748683, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r69892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82448051986 208971104256 :=
  path (face J) hinv route11r69892 (by decide +kernel)

/-- Row (2,11), `t = 70111 + 177147z`: buyer `82706394898 + 208971104256z`. -/
def route11r70111 : Chain :=
  ⟨⟨82706394898, 208971104256⟩, 17,
    [⟨⟨69783520690, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨25816597579, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨34422130162, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨30597448987, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r70111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82706394898 208971104256 :=
  path (face J) hinv route11r70111 (by decide +kernel)

/-- Row (2,11), `t = 70165 + 177147z`: buyer `82770095890 + 208971104256z`. -/
def route11r70165 : Chain :=
  ⟨⟨82770095890, 208971104256⟩, 17,
    [⟨⟨45931522987, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨2153040139, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨61242030676, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r70165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82770095890 208971104256 :=
  path (face J) hinv route11r70165 (by decide +kernel)

/-- Row (2,11), `t = 70201 + 177147z`: buyer `82812563218 + 208971104256z`. -/
def route11r70201 : Chain :=
  ⟨⟨82812563218, 208971104256⟩, 17,
    [⟨⟨65432148715, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨15318363115, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨255594331, 644972544⟩, true, 15, 15⟩,
     ⟨⟨61273452475, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r70201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82812563218 208971104256 :=
  path (face J) hinv route11r70201 (by decide +kernel)

/-- Row (2,11), `t = 70312 + 177147z`: buyer `82943504146 + 208971104256z`. -/
def route11r70312 : Chain :=
  ⟨⟨82943504146, 208971104256⟩, 17,
    [⟨⟨69983581618, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨29126936980, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7671290923, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7671287602, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨30685168180, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r70312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82943504146 208971104256 :=
  path (face J) hinv route11r70312 (by decide +kernel)

/-- Row (2,11), `t = 70372 + 177147z`: buyer `83014283026 + 208971104256z`. -/
def route11r70372 : Chain :=
  ⟨⟨83014283026, 208971104256⟩, 17,
    [⟨⟨17275136059, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨46067029426, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨30711352564, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨61422706036, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨58303584235, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r70372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83014283026 208971104256 :=
  path (face J) hinv route11r70372 (by decide +kernel)

/-- Row (2,11), `t = 70431 + 177147z`: buyer `83083882258 + 208971104256z`. -/
def route11r70431 : Chain :=
  ⟨⟨83083882258, 208971104256⟩, 17,
    [⟨⟨43764349483, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨30737101483, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨25934429332, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨65646524251, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r70431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83083882258 208971104256 :=
  path (face J) hinv route11r70431 (by decide +kernel)

/-- Row (2,11), `t = 70477 + 177147z`: buyer `83138146066 + 208971104256z`. -/
def route11r70477 : Chain :=
  ⟨⟨83138146066, 208971104256⟩, 17,
    [⟨⟨77854102939, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨9731762866, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨974275156, 2448880128⟩, false, 9, 9⟩,
     ⟨⟨3649411099, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨15378588235, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r70477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83138146066 208971104256 :=
  path (face J) hinv route11r70477 (by decide +kernel)

/-- Row (2,11), `t = 70579 + 177147z`: buyer `83258470162 + 208971104256z`. -/
def route11r70579 : Chain :=
  ⟨⟨83258470162, 208971104256⟩, 17,
    [⟨⟨30801690667, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨46202536027, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨43856313499, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r70579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83258470162 208971104256 :=
  path (face J) hinv route11r70579 (by decide +kernel)

/-- Row (2,11), `t = 70585 + 177147z`: buyer `83265548050 + 208971104256z`. -/
def route11r70585 : Chain :=
  ⟨⟨83265548050, 208971104256⟩, 17,
    [⟨⟨21930020875, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨23103231922, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨30804309172, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r70585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83265548050 208971104256 :=
  path (face J) hinv route11r70585 (by decide +kernel)

/-- Row (2,11), `t = 70711 + 177147z`: buyer `83414183698 + 208971104256z`. -/
def route11r70711 : Chain :=
  ⟨⟨83414183698, 208971104256⟩, 17,
    [⟨⟨30859297300, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨50854555, 127401984⟩, true, 19, 19⟩,
     ⟨⟨61718594644, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r70711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83414183698 208971104256 :=
  path (face J) hinv route11r70711 (by decide +kernel)

/-- Row (2,11), `t = 70747 + 177147z`: buyer `83456651026 + 208971104256z`. -/
def route11r70747 : Chain :=
  ⟨⟨83456651026, 208971104256⟩, 17,
    [⟨⟨70416549298, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨34734384244, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨19538090866, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨61750016443, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r70747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83456651026 208971104256 :=
  path (face J) hinv route11r70747 (by decide +kernel)

/-- Row (2,11), `t = 70833 + 177147z`: buyer `83558100754 + 208971104256z`. -/
def route11r70833 : Chain :=
  ⟨⟨83558100754, 208971104256⟩, 17,
    [⟨⟨14671381195, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨29342762443, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨7728134356, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15456269908, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r70833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83558100754 208971104256 :=
  path (face J) hinv route11r70833 (by decide +kernel)

/-- Row (2,11), `t = 70930 + 177147z`: buyer `83672526610 + 208971104256z`. -/
def route11r70930 : Chain :=
  ⟨⟨83672526610, 208971104256⟩, 17,
    [⟨⟨30954871963, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r70930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83672526610 208971104256 :=
  path (face J) hinv route11r70930 (by decide +kernel)

/-- Row (2,11), `t = 70984 + 177147z`: buyer `83736227602 + 208971104256z`. -/
def route11r70984 : Chain :=
  ⟨⟨83736227602, 208971104256⟩, 17,
    [⟨⟨30978438292, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨544542859, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨46467658162, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨61956876628, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r70984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83736227602 208971104256 :=
  path (face J) hinv route11r70984 (by decide +kernel)

/-- Row (2,11), `t = 71000 + 177147z`: buyer `83755101970 + 208971104256z`. -/
def route11r71000 : Chain :=
  ⟨⟨83755101970, 208971104256⟩, 17,
    [⟨⟨6979591828, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨78431846932, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨11029478491, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨15492710539, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨26143949044, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨18612244882, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r71000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83755101970 208971104256 :=
  path (face J) hinv route11r71000 (by decide +kernel)

/-- Row (2,11), `t = 71007 + 177147z`: buyer `83763359506 + 208971104256z`. -/
def route11r71007 : Chain :=
  ⟨⟨83763359506, 208971104256⟩, 17,
    [⟨⟨39754875700, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨26146526482, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨23241356875, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨61976951668, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r71007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83763359506 208971104256 :=
  path (face J) hinv route11r71007 (by decide +kernel)

/-- Row (2,11), `t = 71020 + 177147z`: buyer `83778694930 + 208971104256z`. -/
def route11r71020 : Chain :=
  ⟨⟨83778694930, 208971104256⟩, 17,
    [⟨⟨70688273842, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨9806742523, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨61988298427, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r71020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83778694930 208971104256 :=
  path (face J) hinv route11r71020 (by decide +kernel)

/-- Row (2,11), `t = 71128 + 177147z`: buyer `83906096914 + 208971104256z`. -/
def route11r71128 : Chain :=
  ⟨⟨83906096914, 208971104256⟩, 17,
    [⟨⟨16574043835, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1227706939, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨31041281908, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨78573244843, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r71128_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83906096914 208971104256 :=
  path (face J) hinv route11r71128 (by decide +kernel)

/-- Row (2,11), `t = 71134 + 177147z`: buyer `83913174802 + 208971104256z`. -/
def route11r71134 : Chain :=
  ⟨⟨83913174802, 208971104256⟩, 17,
    [⟨⟨66301767739, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨31043900395, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r71134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83913174802 208971104256 :=
  path (face J) hinv route11r71134 (by decide +kernel)

/-- Row (2,11), `t = 71157 + 177147z`: buyer `83940306706 + 208971104256z`. -/
def route11r71157 : Chain :=
  ⟨⟨83940306706, 208971104256⟩, 17,
    [⟨⟨31053937915, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r71157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83940306706 208971104256 :=
  path (face J) hinv route11r71157 (by decide +kernel)

/-- Row (2,11), `t = 71241 + 177147z`: buyer `84039397138 + 208971104256z`. -/
def route11r71241 : Chain :=
  ⟨⟨84039397138, 208971104256⟩, 17,
    [⟨⟨15545298331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6647647636, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨46635895099, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨34976921266, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨66401498971, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r71241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84039397138 208971104256 :=
  path (face J) hinv route11r71241 (by decide +kernel)

/-- Row (2,11), `t = 71257 + 177147z`: buyer `84058271506 + 208971104256z`. -/
def route11r71257 : Chain :=
  ⟨⟨84058271506, 208971104256⟩, 17,
    [⟨⟨22138804018, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨614966779, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨62195158612, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r71257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84058271506 208971104256 :=
  path (face J) hinv route11r71257 (by decide +kernel)

/-- Row (2,11), `t = 71476 + 177147z`: buyer `84316614418 + 208971104256z`. -/
def route11r71476 : Chain :=
  ⟨⟨84316614418, 208971104256⟩, 17,
    [⟨⟨52638447259, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨39478835467, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨31193153947, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r71476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84316614418 208971104256 :=
  path (face J) hinv route11r71476 (by decide +kernel)

/-- Row (2,11), `t = 71749 + 177147z`: buyer `84638658322 + 208971104256z`. -/
def route11r71749 : Chain :=
  ⟨⟨84638658322, 208971104256⟩, 17,
    [⟨⟨31312294939, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r71749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84638658322 208971104256 :=
  path (face J) hinv route11r71749 (by decide +kernel)

/-- Row (2,11), `t = 71988 + 177147z`: buyer `84920594194 + 208971104256z`. -/
def route11r71988 : Chain :=
  ⟨⟨84920594194, 208971104256⟩, 17,
    [⟨⟨7854149458, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨23562448372, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨393150898, 967458816⟩, false, 14, 14⟩,
     ⟨⟨2485101979, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨22365917812, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r71988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84920594194 208971104256 :=
  path (face J) hinv route11r71988 (by decide +kernel)

/-- Row (2,11), `t = 72106 + 177147z`: buyer `85059792658 + 208971104256z`. -/
def route11r72106 : Chain :=
  ⟨⟨85059792658, 208971104256⟩, 17,
    [⟨⟨15734047339, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨31468094740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨933440788, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨70803213067, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r72106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85059792658 208971104256 :=
  path (face J) hinv route11r72106 (by decide +kernel)

/-- Row (2,11), `t = 72112 + 177147z`: buyer `85066870546 + 208971104256z`. -/
def route11r72112 : Chain :=
  ⟨⟨85066870546, 208971104256⟩, 17,
    [⟨⟨35404552306, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨15735356587, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨829794187, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨62941426363, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r72112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85066870546 208971104256 :=
  path (face J) hinv route11r72112 (by decide +kernel)

/-- Row (2,11), `t = 72177 + 177147z`: buyer `85143547666 + 208971104256z`. -/
def route11r72177 : Chain :=
  ⟨⟨85143547666, 208971104256⟩, 17,
    [⟨⟨6644337202, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨11212319026, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨62998160203, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6644337211, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨31499080084, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r72177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85143547666 208971104256 :=
  path (face J) hinv route11r72177 (by decide +kernel)

/-- Row (2,11), `t = 72295 + 177147z`: buyer `85282746130 + 208971104256z`. -/
def route11r72295 : Chain :=
  ⟨⟨85282746130, 208971104256⟩, 17,
    [⟨⟨7487099794, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨26620799275, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨31550576923, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r72295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85282746130 208971104256 :=
  path (face J) hinv route11r72295 (by decide +kernel)

/-- Row (2,11), `t = 72326 + 177147z`: buyer `85319315218 + 208971104256z`. -/
def route11r72326 : Chain :=
  ⟨⟨85319315218, 208971104256⟩, 17,
    [⟨⟨75839391307, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨1248385042, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨63128211508, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r72326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85319315218 208971104256 :=
  path (face J) hinv route11r72326 (by decide +kernel)

/-- Row (2,11), `t = 72621 + 177147z`: buyer `85667311378 + 208971104256z`. -/
def route11r72621 : Chain :=
  ⟨⟨85667311378, 208971104256⟩, 17,
    [⟨⟨3961605979, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15846423922, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15846423931, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15041722699, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨40111260562, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r72621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85667311378 208971104256 :=
  path (face J) hinv route11r72621 (by decide +kernel)

/-- Row (2,11), `t = 72741 + 177147z`: buyer `85808869138 + 208971104256z`. -/
def route11r72741 : Chain :=
  ⟨⟨85808869138, 208971104256⟩, 17,
    [⟨⟨63490435003, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨40177541035, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨35713369810, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨30133155691, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r72741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85808869138 208971104256 :=
  path (face J) hinv route11r72741 (by decide +kernel)

/-- Row (2,11), `t = 72760 + 177147z`: buyer `85831282450 + 208971104256z`. -/
def route11r72760 : Chain :=
  ⟨⟨85831282450, 208971104256⟩, 17,
    [⟨⟨16954327387, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨31753509355, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨71445396052, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨63507018763, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r72760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85831282450 208971104256 :=
  path (face J) hinv route11r72760 (by decide +kernel)

/-- Row (2,11), `t = 72766 + 177147z`: buyer `85838360338 + 208971104256z`. -/
def route11r72766 : Chain :=
  ⟨⟨85838360338, 208971104256⟩, 17,
    [⟨⟨72426116530, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨31756127860, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26794232884, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨45215267995, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r72766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85838360338 208971104256 :=
  path (face J) hinv route11r72766 (by decide +kernel)

/-- Row (2,11), `t = 72841 + 177147z`: buyer `85926833938 + 208971104256z`. -/
def route11r72841 : Chain :=
  ⟨⟨85926833938, 208971104256⟩, 17,
    [⟨⟨16973201755, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨22630935700, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10058193586, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨31788858907, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r72841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85926833938 208971104256 :=
  path (face J) hinv route11r72841 (by decide +kernel)

/-- Row (2,11), `t = 72917 + 177147z`: buyer `86016487186 + 208971104256z`. -/
def route11r72917 : Chain :=
  ⟨⟨86016487186, 208971104256⟩, 17,
    [⟨⟨23866519762, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨994438324, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1988876692, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨157323250, 382205952⟩, false, 19, 19⟩,
     ⟨⟨19114774930, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r72917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86016487186 208971104256 :=
  path (face J) hinv route11r72917 (by decide +kernel)

/-- Row (2,11), `t = 72997 + 177147z`: buyer `86110859026 + 208971104256z`. -/
def route11r72997 : Chain :=
  ⟨⟨86110859026, 208971104256⟩, 17,
    [⟨⟨72656037298, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨63713878939, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1259966827, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨139996315, 339738624⟩, true, 22, 22⟩,
     ⟨⟨35839056907, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r72997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86110859026 208971104256 :=
  path (face J) hinv route11r72997 (by decide +kernel)

/-- Row (2,11), `t = 73115 + 177147z`: buyer `86250057490 + 208971104256z`. -/
def route11r73115 : Chain :=
  ⟨⟨86250057490, 208971104256⟩, 17,
    [⟨⟨35896990834, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨31908436372, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1121780971, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨473251339, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨19166679442, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r73115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86250057490 208971104256 :=
  path (face J) hinv route11r73115 (by decide +kernel)

/-- Row (2,11), `t = 73181 + 177147z`: buyer `86327914258 + 208971104256z`. -/
def route11r73181 : Chain :=
  ⟨⟨86327914258, 208971104256⟩, 17,
    [⟨⟨63874479259, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r73181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86327914258 208971104256 :=
  path (face J) hinv route11r73181 (by decide +kernel)

/-- Row (2,11), `t = 73365 + 177147z`: buyer `86544969490 + 208971104256z`. -/
def route11r73365 : Chain :=
  ⟨⟨86544969490, 208971104256⟩, 17,
    [⟨⟨30391649074, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨64035079570, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r73365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86544969490 208971104256 :=
  path (face J) hinv route11r73365 (by decide +kernel)

/-- Row (2,11), `t = 73454 + 177147z`: buyer `86649958162 + 208971104256z`. -/
def route11r73454 : Chain :=
  ⟨⟨86649958162, 208971104256⟩, 17,
    [⟨⟨64112761243, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r73454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86649958162 208971104256 :=
  path (face J) hinv route11r73454 (by decide +kernel)

/-- Row (2,11), `t = 73482 + 177147z`: buyer `86682988306 + 208971104256z`. -/
def route11r73482 : Chain :=
  ⟨⟨86682988306, 208971104256⟩, 17,
    [⟨⟨7610029147, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨20293411060, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨32068600084, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32068600210, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r73482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86682988306 208971104256 :=
  path (face J) hinv route11r73482 (by decide +kernel)

/-- Row (2,11), `t = 73524 + 177147z`: buyer `86732533522 + 208971104256z`. -/
def route11r73524 : Chain :=
  ⟨⟨86732533522, 208971104256⟩, 17,
    [⟨⟨64173859156, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨48130395058, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨501358267, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨40610020267, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r73524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86732533522 208971104256 :=
  path (face J) hinv route11r73524 (by decide +kernel)

/-- Row (2,11), `t = 73681 + 177147z`: buyer `86917738258 + 208971104256z`. -/
def route11r73681 : Chain :=
  ⟨⟨86917738258, 208971104256⟩, 17,
    [⟨⟨34337871883, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2861489323, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨72349754779, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨64310893147, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r73681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86917738258 208971104256 :=
  path (face J) hinv route11r73681 (by decide +kernel)

/-- Row (2,11), `t = 73829 + 177147z`: buyer `87092326162 + 208971104256z`. -/
def route11r73829 : Chain :=
  ⟨⟨87092326162, 208971104256⟩, 17,
    [⟨⟨77415401035, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨64440071659, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r73829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87092326162 208971104256 :=
  path (face J) hinv route11r73829 (by decide +kernel)

/-- Row (2,11), `t = 73888 + 177147z`: buyer `87161925394 + 208971104256z`. -/
def route11r73888 : Chain :=
  ⟨⟨87161925394, 208971104256⟩, 17,
    [⟨⟨68868681787, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨16122892123, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r73888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87161925394 208971104256 :=
  path (face J) hinv route11r73888 (by decide +kernel)

/-- Row (2,11), `t = 74122 + 177147z`: buyer `87437963026 + 208971104256z`. -/
def route11r74122 : Chain :=
  ⟨⟨87437963026, 208971104256⟩, 17,
    [⟨⟨46057857067, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨64695809332, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨64695810187, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨36391393234, 86973087744⟩, true, 30, 30⟩], 17⟩

theorem row11r74122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87437963026 208971104256 :=
  path (face J) hinv route11r74122 (by decide +kernel)

/-- Row (2,11), `t = 74157 + 177147z`: buyer `87479250706 + 208971104256z`. -/
def route11r74157 : Chain :=
  ⟨⟨87479250706, 208971104256⟩, 17,
    [⟨⟨13653216379, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8090794891, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13653216370, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨32363179579, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨69119407963, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r74157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87479250706 208971104256 :=
  path (face J) hinv route11r74157 (by decide +kernel)

/-- Row (2,11), `t = 74262 + 177147z`: buyer `87603113746 + 208971104256z`. -/
def route11r74262 : Chain :=
  ⟨⟨87603113746, 208971104256⟩, 17,
    [⟨⟨20508822226, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨854534260, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨8102250802, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16204501522, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r74262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87603113746 208971104256 :=
  path (face J) hinv route11r74262 (by decide +kernel)

/-- Row (2,11), `t = 74301 + 177147z`: buyer `87649120018 + 208971104256z`. -/
def route11r74301 : Chain :=
  ⟨⟨87649120018, 208971104256⟩, 17,
    [⟨⟨23084541883, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨48639034738, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨32426023186, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r74301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87649120018 208971104256 :=
  path (face J) hinv route11r74301 (by decide +kernel)

/-- Row (2,11), `t = 74456 + 177147z`: buyer `87831965458 + 208971104256z`. -/
def route11r74456 : Chain :=
  ⟨⟨87831965458, 208971104256⟩, 17,
    [⟨⟨7319330452, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨16246833652, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6092562619, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2570299858, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨19518214546, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r74456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87831965458 208971104256 :=
  path (face J) hinv route11r74456 (by decide +kernel)

/-- Row (2,11), `t = 74464 + 177147z`: buyer `87841402642 + 208971104256z`. -/
def route11r74464 : Chain :=
  ⟨⟨87841402642, 208971104256⟩, 17,
    [⟨⟨23135184235, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨64994316859, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6093217243, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨8675694091, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨64994317300, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r74464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87841402642 208971104256 :=
  path (face J) hinv route11r74464 (by decide +kernel)

/-- Row (2,11), `t = 74562 + 177147z`: buyer `87957008146 + 208971104256z`. -/
def route11r74562 : Chain :=
  ⟨⟨87957008146, 208971104256⟩, 17,
    [⟨⟨32539927195, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19546001803, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨78184007218, 185752092672⟩, false, 20, 20⟩,
     ⟨⟨18303709051, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨69496895323, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r74562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87957008146 208971104256 :=
  path (face J) hinv route11r74562 (by decide +kernel)

/-- Row (2,11), `t = 74652 + 177147z`: buyer `88063176466 + 208971104256z`. -/
def route11r74652 : Chain :=
  ⟨⟨88063176466, 208971104256⟩, 17,
    [⟨⟨16289602219, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨24434403355, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨24434403346, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r74652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88063176466 208971104256 :=
  path (face J) hinv route11r74652 (by decide +kernel)

/-- Row (2,11), `t = 74707 + 177147z`: buyer `88128057106 + 208971104256z`. -/
def route11r74707 : Chain :=
  ⟨⟨88128057106, 208971104256⟩, 17,
    [⟨⟨16301603602, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨30947575627, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨65206414450, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r74707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88128057106 208971104256 :=
  path (face J) hinv route11r74707 (by decide +kernel)

/-- Row (2,11), `t = 74737 + 177147z`: buyer `88163446546 + 208971104256z`. -/
def route11r74737 : Chain :=
  ⟨⟨88163446546, 208971104256⟩, 17,
    [⟨⟨27520002802, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨32616299611, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30960002836, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨86097115, 204073344⟩, true, 7, 7⟩,
     ⟨⟨24462224731, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r74737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88163446546 208971104256 :=
  path (face J) hinv route11r74737 (by decide +kernel)

/-- Row (2,11), `t = 74773 + 177147z`: buyer `88205913874 + 208971104256z`. -/
def route11r74773 : Chain :=
  ⟨⟨88205913874, 208971104256⟩, 17,
    [⟨⟨17423390386, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨65264021083, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r74773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88205913874 208971104256 :=
  path (face J) hinv route11r74773 (by decide +kernel)

/-- Row (2,11), `t = 74928 + 177147z`: buyer `88388759314 + 208971104256z`. -/
def route11r74928 : Chain :=
  ⟨⟨88388759314, 208971104256⟩, 17,
    [⟨⟨65399309362, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32699654164, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨31039125355, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r74928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88388759314 208971104256 :=
  path (face J) hinv route11r74928 (by decide +kernel)

/-- Row (2,11), `t = 74980 + 177147z`: buyer `88450101010 + 208971104256z`. -/
def route11r74980 : Chain :=
  ⟨⟨88450101010, 208971104256⟩, 17,
    [⟨⟨18406320859, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨20707110964, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨65444696434, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r74980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88450101010 208971104256 :=
  path (face J) hinv route11r74980 (by decide +kernel)

/-- Row (2,11), `t = 74995 + 177147z`: buyer `88467795730 + 208971104256z`. -/
def route11r74995 : Chain :=
  ⟨⟨88467795730, 208971104256⟩, 17,
    [⟨⟨27615004660, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨15533439922, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨4091111803, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r74995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88467795730 208971104256 :=
  path (face J) hinv route11r74995 (by decide +kernel)

/-- Row (2,11), `t = 75206 + 177147z`: buyer `88716701458 + 208971104256z`. -/
def route11r75206 : Chain :=
  ⟨⟨88716701458, 208971104256⟩, 17,
    [⟨⟨78859290187, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨32820977755, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r75206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88716701458 208971104256 :=
  path (face J) hinv route11r75206 (by decide +kernel)

/-- Row (2,11), `t = 75229 + 177147z`: buyer `88743833362 + 208971104256z`. -/
def route11r75229 : Chain :=
  ⟨⟨88743833362, 208971104256⟩, 17,
    [⟨⟨46745722900, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨32831015275, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r75229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88743833362 208971104256 :=
  path (face J) hinv route11r75229 (by decide +kernel)

/-- Row (2,11), `t = 75253 + 177147z`: buyer `88772144914 + 208971104256z`. -/
def route11r75253 : Chain :=
  ⟨⟨88772144914, 208971104256⟩, 17,
    [⟨⟨11690158996, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20782504882, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨65682978418, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r75253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88772144914 208971104256 :=
  path (face J) hinv route11r75253 (by decide +kernel)

/-- Row (2,11), `t = 75300 + 177147z`: buyer `88827588370 + 208971104256z`. -/
def route11r75300 : Chain :=
  ⟨⟨88827588370, 208971104256⟩, 17,
    [⟨⟨65724001291, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41590969588, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r75300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88827588370 208971104256 :=
  path (face J) hinv route11r75300 (by decide +kernel)

/-- Row (2,11), `t = 75467 + 177147z`: buyer `89024589586 + 208971104256z`. -/
def route11r75467 : Chain :=
  ⟨⟨89024589586, 208971104256⟩, 17,
    [⟨⟨65869763563, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r75467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89024589586 208971104256 :=
  path (face J) hinv route11r75467 (by decide +kernel)

/-- Row (2,11), `t = 75525 + 177147z`: buyer `89093009170 + 208971104256z`. -/
def route11r75525 : Chain :=
  ⟨⟨89093009170, 208971104256⟩, 17,
    [⟨⟨13905081748, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2060012107, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨32960193787, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r75525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89093009170 208971104256 :=
  path (face J) hinv route11r75525 (by decide +kernel)

/-- Row (2,11), `t = 75589 + 177147z`: buyer `89168506642 + 208971104256z`. -/
def route11r75589 : Chain :=
  ⟨⟨89168506642, 208971104256⟩, 17,
    [⟨⟨70454128699, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨65976248539, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨7828236523, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨12370546603, 28991029248⟩, false, 30, 30⟩], 17⟩

theorem row11r75589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89168506642 208971104256 :=
  path (face J) hinv route11r75589 (by decide +kernel)

/-- Row (2,11), `t = 75592 + 177147z`: buyer `89172045586 + 208971104256z`. -/
def route11r75592 : Chain :=
  ⟨⟨89172045586, 208971104256⟩, 17,
    [⟨⟨65978867035, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r75592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89172045586 208971104256 :=
  path (face J) hinv route11r75592 (by decide +kernel)

/-- Row (2,11), `t = 75627 + 177147z`: buyer `89213333266 + 208971104256z`. -/
def route11r75627 : Chain :=
  ⟨⟨89213333266, 208971104256⟩, 17,
    [⟨⟨46993031515, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨13923861202, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨23496515803, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨16502354002, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r75627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89213333266 208971104256 :=
  path (face J) hinv route11r75627 (by decide +kernel)

/-- Row (2,11), `t = 75711 + 177147z`: buyer `89312423698 + 208971104256z`. -/
def route11r75711 : Chain :=
  ⟨⟨89312423698, 208971104256⟩, 17,
    [⟨⟨49562050132, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨33041366740, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4186519858, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨20908989883, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨41817979819, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r75711_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89312423698 208971104256 :=
  path (face J) hinv route11r75711 (by decide +kernel)

/-- Row (2,11), `t = 75790 + 177147z`: buyer `89405615890 + 208971104256z`. -/
def route11r75790 : Chain :=
  ⟨⟨89405615890, 208971104256⟩, 17,
    [⟨⟨16537921723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨275943259, 644972544⟩, true, 15, 15⟩,
     ⟨⟨6976935730, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨55815485851, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r75790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89405615890 208971104256 :=
  path (face J) hinv route11r75790 (by decide +kernel)

/-- Row (2,11), `t = 75798 + 177147z`: buyer `89415053074 + 208971104256z`. -/
def route11r75798 : Chain :=
  ⟨⟨89415053074, 208971104256⟩, 17,
    [⟨⟨26493349042, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨23549643595, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨33079334779, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r75798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89415053074 208971104256 :=
  path (face J) hinv route11r75798 (by decide +kernel)

/-- Row (2,11), `t = 75799 + 177147z`: buyer `89416232722 + 208971104256z`. -/
def route11r75799 : Chain :=
  ⟨⟨89416232722, 208971104256⟩, 17,
    [⟨⟨16539885586, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨55822113883, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16539885595, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r75799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89416232722 208971104256 :=
  path (face J) hinv route11r75799 (by decide +kernel)

/-- Row (2,11), `t = 75822 + 177147z`: buyer `89443364626 + 208971104256z`. -/
def route11r75822 : Chain :=
  ⟨⟨89443364626, 208971104256⟩, 17,
    [⟨⟨24817356523, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨24817356532, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨8272452178, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r75822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89443364626 208971104256 :=
  path (face J) hinv route11r75822 (by decide +kernel)

/-- Row (2,11), `t = 75865 + 177147z`: buyer `89494089490 + 208971104256z`. -/
def route11r75865 : Chain :=
  ⟨⟨89494089490, 208971104256⟩, 17,
    [⟨⟨66217149019, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r75865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89494089490 208971104256 :=
  path (face J) hinv route11r75865 (by decide +kernel)

/-- Row (2,11), `t = 75911 + 177147z`: buyer `89548353298 + 208971104256z`. -/
def route11r75911 : Chain :=
  ⟨⟨89548353298, 208971104256⟩, 17,
    [⟨⟨7462362772, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨9317432683, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨66257299099, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨31446335314, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r75911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89548353298 208971104256 :=
  path (face J) hinv route11r75911 (by decide +kernel)

/-- Row (2,11), `t = 75953 + 177147z`: buyer `89597898514 + 208971104256z`. -/
def route11r75953 : Chain :=
  ⟨⟨89597898514, 208971104256⟩, 17,
    [⟨⟨39821288212, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨49720468402, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨33146978932, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r75953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89597898514 208971104256 :=
  path (face J) hinv route11r75953 (by decide +kernel)

/-- Row (2,11), `t = 75967 + 177147z`: buyer `89614413586 + 208971104256z`. -/
def route11r75967 : Chain :=
  ⟨⟨89614413586, 208971104256⟩, 17,
    [⟨⟨7867383355, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨194256379, 452984832⟩, true, 24, 24⟩,
     ⟨⟨8288272180, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨66306177451, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r75967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89614413586 208971104256 :=
  path (face J) hinv route11r75967 (by decide +kernel)

/-- Row (2,11), `t = 76048 + 177147z`: buyer `89709965074 + 208971104256z`. -/
def route11r76048 : Chain :=
  ⟨⟨89709965074, 208971104256⟩, 17,
    [⟨⟨70881947668, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨31503087883, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨2625257323, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨738353611, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨33188438251, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r76048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89709965074 208971104256 :=
  path (face J) hinv route11r76048 (by decide +kernel)

/-- Row (2,11), `t = 76095 + 177147z`: buyer `89765408530 + 208971104256z`. -/
def route11r76095 : Chain :=
  ⟨⟨89765408530, 208971104256⟩, 17,
    [⟨⟨8302237426, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨24906712276, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨24906712267, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨66417899410, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r76095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89765408530 208971104256 :=
  path (face J) hinv route11r76095 (by decide +kernel)

/-- Row (2,11), `t = 76138 + 177147z`: buyer `89816133394 + 208971104256z`. -/
def route11r76138 : Chain :=
  ⟨⟨89816133394, 208971104256⟩, 17,
    [⟨⟨66455431003, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r76138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89816133394 208971104256 :=
  path (face J) hinv route11r76138 (by decide +kernel)

/-- Row (2,11), `t = 76201 + 177147z`: buyer `89890451218 + 208971104256z`. -/
def route11r76201 : Chain :=
  ⟨⟨89890451218, 208971104256⟩, 17,
    [⟨⟨75845068210, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21044312308, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨739839115, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨16627604788, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r76201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89890451218 208971104256 :=
  path (face J) hinv route11r76201 (by decide +kernel)

/-- Row (2,11), `t = 76345 + 177147z`: buyer `90060320530 + 208971104256z`. -/
def route11r76345 : Chain :=
  ⟨⟨90060320530, 208971104256⟩, 17,
    [⟨⟨63252241579, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨16659026587, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r76345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90060320530 208971104256 :=
  path (face J) hinv route11r76345 (by decide +kernel)

/-- Row (2,11), `t = 76474 + 177147z`: buyer `90212495122 + 208971104256z`. -/
def route11r76474 : Chain :=
  ⟨⟨90212495122, 208971104256⟩, 17,
    [⟨⟨17819752114, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨25030762939, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨16687175284, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r76474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90212495122 208971104256 :=
  path (face J) hinv route11r76474 (by decide +kernel)

/-- Row (2,11), `t = 76594 + 177147z`: buyer `90354052882 + 208971104256z`. -/
def route11r76594 : Chain :=
  ⟨⟨90354052882, 208971104256⟩, 17,
    [⟨⟨33426720235, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r76594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90354052882 208971104256 :=
  path (face J) hinv route11r76594 (by decide +kernel)

/-- Row (2,11), `t = 76710 + 177147z`: buyer `90490892050 + 208971104256z`. -/
def route11r76710 : Chain :=
  ⟨⟨90490892050, 208971104256⟩, 17,
    [⟨⟨75324024523, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨16738672123, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r76710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90490892050 208971104256 :=
  path (face J) hinv route11r76710 (by decide +kernel)

/-- Row (2,11), `t = 76804 + 177147z`: buyer `90601778962 + 208971104256z`. -/
def route11r76804 : Chain :=
  ⟨⟨90601778962, 208971104256⟩, 17,
    [⟨⟨71586590779, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨8379591787, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7070280571, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r76804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90601778962 208971104256 :=
  path (face J) hinv route11r76804 (by decide +kernel)

/-- Row (2,11), `t = 76867 + 177147z`: buyer `90676096786 + 208971104256z`. -/
def route11r76867 : Chain :=
  ⟨⟨90676096786, 208971104256⟩, 17,
    [⟨⟨28304320411, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨33545861227, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r76867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90676096786 208971104256 :=
  path (face J) hinv route11r76867 (by decide +kernel)

/-- Row (2,11), `t = 76891 + 177147z`: buyer `90704408338 + 208971104256z`. -/
def route11r76891 : Chain :=
  ⟨⟨90704408338, 208971104256⟩, 17,
    [⟨⟨43049162548, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨56626315579, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16778167579, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r76891_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90704408338 208971104256 :=
  path (face J) hinv route11r76891 (by decide +kernel)

/-- Row (2,11), `t = 77020 + 177147z`: buyer `90856582930 + 208971104256z`. -/
def route11r77020 : Chain :=
  ⟨⟨90856582930, 208971104256⟩, 17,
    [⟨⟨23929305778, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨7976435275, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨16806316276, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r77020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90856582930 208971104256 :=
  path (face J) hinv route11r77020 (by decide +kernel)

/-- Row (2,11), `t = 77059 + 177147z`: buyer `90902589202 + 208971104256z`. -/
def route11r77059 : Chain :=
  ⟨⟨90902589202, 208971104256⟩, 17,
    [⟨⟨67259305387, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r77059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90902589202 208971104256 :=
  path (face J) hinv route11r77059 (by decide +kernel)

/-- Row (2,11), `t = 77109 + 177147z`: buyer `90961571602 + 208971104256z`. -/
def route11r77109 : Chain :=
  ⟨⟨90961571602, 208971104256⟩, 17,
    [⟨⟨85180292011, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨33651472843, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16825736692, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨75715815124, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r77109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90961571602 208971104256 :=
  path (face J) hinv route11r77109 (by decide +kernel)

/-- Row (2,11), `t = 77118 + 177147z`: buyer `90972188434 + 208971104256z`. -/
def route11r77118 : Chain :=
  ⟨⟨90972188434, 208971104256⟩, 17,
    [⟨⟨47919506635, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨42595117003, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨67310802226, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r77118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90972188434 208971104256 :=
  path (face J) hinv route11r77118 (by decide +kernel)

/-- Row (2,11), `t = 77256 + 177147z`: buyer `91134979858 + 208971104256z`. -/
def route11r77256 : Chain :=
  ⟨⟨91134979858, 208971104256⟩, 17,
    [⟨⟨27002956978, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨56895119218, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16857813115, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r77256_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91134979858 208971104256 :=
  path (face J) hinv route11r77256 (by decide +kernel)

/-- Row (2,11), `t = 77293 + 177147z`: buyer `91178626834 + 208971104256z`. -/
def route11r77293 : Chain :=
  ⟨⟨91178626834, 208971104256⟩, 17,
    [⟨⟨54031778866, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨67463546635, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12649414996, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨16865886772, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r77293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91178626834 208971104256 :=
  path (face J) hinv route11r77293 (by decide +kernel)

/-- Row (2,11), `t = 77398 + 177147z`: buyer `91302489874 + 208971104256z`. -/
def route11r77398 : Chain :=
  ⟨⟨91302489874, 208971104256⟩, 17,
    [⟨⟨8015582098, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨25333197787, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨67555194004, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r77398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91302489874 208971104256 :=
  path (face J) hinv route11r77398 (by decide +kernel)

/-- Row (2,11), `t = 77531 + 177147z`: buyer `91459383058 + 208971104256z`. -/
def route11r77531 : Chain :=
  ⟨⟨91459383058, 208971104256⟩, 17,
    [⟨⟨24088067956, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨8458910002, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33835640050, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r77531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91459383058 208971104256 :=
  path (face J) hinv route11r77531 (by decide +kernel)

/-- Row (2,11), `t = 77566 + 177147z`: buyer `91500670738 + 208971104256z`. -/
def route11r77566 : Chain :=
  ⟨⟨91500670738, 208971104256⟩, 17,
    [⟨⟨7140427282, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨33850914571, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16925457268, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r77566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91500670738 208971104256 :=
  path (face J) hinv route11r77566 (by decide +kernel)

/-- Row (2,11), `t = 77664 + 177147z`: buyer `91616276242 + 208971104256z`. -/
def route11r77664 : Chain :=
  ⟨⟨91616276242, 208971104256⟩, 17,
    [⟨⟨57195590194, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16946841547, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨67787366194, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r77664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91616276242 208971104256 :=
  path (face J) hinv route11r77664 (by decide +kernel)

/-- Row (2,11), `t = 77730 + 177147z`: buyer `91694133010 + 208971104256z`. -/
def route11r77730 : Chain :=
  ⟨⟨91694133010, 208971104256⟩, 17,
    [⟨⟨5366643355, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨18112421332, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1060077682, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨67844972827, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r77730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91694133010 208971104256 :=
  path (face J) hinv route11r77730 (by decide +kernel)

/-- Row (2,11), `t = 77793 + 177147z`: buyer `91768450834 + 208971104256z`. -/
def route11r77793 : Chain :=
  ⟨⟨91768450834, 208971104256⟩, 17,
    [⟨⟨67899960946, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨16974990235, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨38193728050, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r77793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91768450834 208971104256 :=
  path (face J) hinv route11r77793 (by decide +kernel)

/-- Row (2,11), `t = 77839 + 177147z`: buyer `91822714642 + 208971104256z`. -/
def route11r77839 : Chain :=
  ⟨⟨91822714642, 208971104256⟩, 17,
    [⟨⟨77475415474, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨12091880116, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨40810096756, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨16985027764, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r77839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91822714642 208971104256 :=
  path (face J) hinv route11r77839 (by decide +kernel)

/-- Row (2,11), `t = 77937 + 177147z`: buyer `91938320146 + 208971104256z`. -/
def route11r77937 : Chain :=
  ⟨⟨91938320146, 208971104256⟩, 17,
    [⟨⟨43047480466, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨5380935058, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨99646939, 226492416⟩, true, 23, 23⟩,
     ⟨⟨68025648178, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r77937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91938320146 208971104256 :=
  path (face J) hinv route11r77937 (by decide +kernel)

/-- Row (2,11), `t = 77964 + 177147z`: buyer `91970170642 + 208971104256z`. -/
def route11r77964 : Chain :=
  ⟨⟨91970170642, 208971104256⟩, 17,
    [⟨⟨48445192747, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨68049214507, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨64593590356, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨72667789147, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r77964_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91970170642 208971104256 :=
  path (face J) hinv route11r77964 (by decide +kernel)

/-- Row (2,11), `t = 77992 + 177147z`: buyer `92003200786 + 208971104256z`. -/
def route11r77992 : Chain :=
  ⟨⟨92003200786, 208971104256⟩, 17,
    [⟨⟨24231295666, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨252409330, 573308928⟩, true, 18, 18⟩,
     ⟨⟨448727698, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨17018413426, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r77992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92003200786 208971104256 :=
  path (face J) hinv route11r77992 (by decide +kernel)

/-- Row (2,11), `t = 78026 + 177147z`: buyer `92043308818 + 208971104256z`. -/
def route11r78026 : Chain :=
  ⟨⟨92043308818, 208971104256⟩, 17,
    [⟨⟨21548319211, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨68103329851, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r78026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92043308818 208971104256 :=
  path (face J) hinv route11r78026 (by decide +kernel)

/-- Row (2,11), `t = 78151 + 177147z`: buyer `92190764818 + 208971104256z`. -/
def route11r78151 : Chain :=
  ⟨⟨92190764818, 208971104256⟩, 17,
    [⟨⟨27315782155, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨4321442098, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4552630354, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨13657891060, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨68212433323, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r78151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92190764818 208971104256 :=
  path (face J) hinv route11r78151 (by decide +kernel)

/-- Row (2,11), `t = 78240 + 177147z`: buyer `92295753490 + 208971104256z`. -/
def route11r78240 : Chain :=
  ⟨⟨92295753490, 208971104256⟩, 17,
    [⟨⟨36462519883, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨68290114996, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r78240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92295753490 208971104256 :=
  path (face J) hinv route11r78240 (by decide +kernel)

/-- Row (2,11), `t = 78573 + 177147z`: buyer `92688576274 + 208971104256z`. -/
def route11r78573 : Chain :=
  ⟨⟨92688576274, 208971104256⟩, 17,
    [⟨⟨68580766603, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨68580766612, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8572595698, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32549074795, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r78573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92688576274 208971104256 :=
  path (face J) hinv route11r78573 (by decide +kernel)

/-- Row (2,11), `t = 78637 + 177147z`: buyer `92764073746 + 208971104256z`. -/
def route11r78637 : Chain :=
  ⟨⟨92764073746, 208971104256⟩, 17,
    [⟨⟨78269687218, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨27485651476, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨24431690251, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5429264500, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨34318313812, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r78637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92764073746 208971104256 :=
  path (face J) hinv route11r78637 (by decide +kernel)

/-- Row (2,11), `t = 78755 + 177147z`: buyer `92903272210 + 208971104256z`. -/
def route11r78755 : Chain :=
  ⟨⟨92903272210, 208971104256⟩, 17,
    [⟨⟨36702527275, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1812470482, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨34369810651, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨57999055474, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r78755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92903272210 208971104256 :=
  path (face J) hinv route11r78755 (by decide +kernel)

/-- Row (2,11), `t = 78802 + 177147z`: buyer `92958715666 + 208971104256z`. -/
def route11r78802 : Chain :=
  ⟨⟨92958715666, 208971104256⟩, 17,
    [⟨⟨73448861716, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨87050502955, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨77378224852, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨17195161051, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r78802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92958715666 208971104256 :=
  path (face J) hinv route11r78802 (by decide +kernel)

/-- Row (2,11), `t = 78841 + 177147z`: buyer `93004721938 + 208971104256z`. -/
def route11r78841 : Chain :=
  ⟨⟨93004721938, 208971104256⟩, 17,
    [⟨⟨4300917778, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨34407342226, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6123767698, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨27556954642, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨48990141595, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r78841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93004721938 208971104256 :=
  path (face J) hinv route11r78841 (by decide +kernel)

/-- Row (2,11), `t = 78910 + 177147z`: buyer `93086117650 + 208971104256z`. -/
def route11r78910 : Chain :=
  ⟨⟨93086117650, 208971104256⟩, 17,
    [⟨⟨73549525051, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨38742136651, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨34437454804, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r78910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93086117650 208971104256 :=
  path (face J) hinv route11r78910 (by decide +kernel)

/-- Row (2,11), `t = 78936 + 177147z`: buyer `93116788498 + 208971104256z`. -/
def route11r78936 : Chain :=
  ⟨⟨93116788498, 208971104256⟩, 17,
    [⟨⟨49049172523, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨34448801554, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨73573758811, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r78936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93116788498 208971104256 :=
  path (face J) hinv route11r78936 (by decide +kernel)

/-- Row (2,11), `t = 79084 + 177147z`: buyer `93291376402 + 208971104256z`. -/
def route11r79084 : Chain :=
  ⟨⟨93291376402, 208971104256⟩, 17,
    [⟨⟨32760757675, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨767830258, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨17256695410, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r79084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93291376402 208971104256 :=
  path (face J) hinv route11r79084 (by decide +kernel)

/-- Row (2,11), `t = 79183 + 177147z`: buyer `93408161554 + 208971104256z`. -/
def route11r79183 : Chain :=
  ⟨⟨93408161554, 208971104256⟩, 17,
    [⟨⟨55352984626, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨539946802, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨34556595796, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r79183_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93408161554 208971104256 :=
  path (face J) hinv route11r79183 (by decide +kernel)

/-- Row (2,11), `t = 79630 + 177147z`: buyer `93935464210 + 208971104256z`. -/
def route11r79630 : Chain :=
  ⟨⟨93935464210, 208971104256⟩, 17,
    [⟨⟨79258047922, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨58643447851, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨19547815636, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨17375836402, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r79630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93935464210 208971104256 :=
  path (face J) hinv route11r79630 (by decide +kernel)

/-- Row (2,11), `t = 79667 + 177147z`: buyer `93979111186 + 208971104256z`. -/
def route11r79667 : Chain :=
  ⟨⟨93979111186, 208971104256⟩, 17,
    [⟨⟨39113797618, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨17383910059, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨20884246930, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r79667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93979111186 208971104256 :=
  path (face J) hinv route11r79667 (by decide +kernel)

/-- Row (2,11), `t = 79669 + 177147z`: buyer `93981470482 + 208971104256z`. -/
def route11r79669 : Chain :=
  ⟨⟨93981470482, 208971104256⟩, 17,
    [⟨⟨12376160722, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨34768692946, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r79669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93981470482 208971104256 :=
  path (face J) hinv route11r79669 (by decide +kernel)

/-- Row (2,11), `t = 79720 + 177147z`: buyer `94041632530 + 208971104256z`. -/
def route11r79720 : Chain :=
  ⟨⟨94041632530, 208971104256⟩, 17,
    [⟨⟨79347627442, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨52186425076, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨69581900107, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r79720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94041632530 208971104256 :=
  path (face J) hinv route11r79720 (by decide +kernel)

/-- Row (2,11), `t = 79757 + 177147z`: buyer `94085279506 + 208971104256z`. -/
def route11r79757 : Chain :=
  ⟨⟨94085279506, 208971104256⟩, 17,
    [⟨⟨7840439956, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨69614194708, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨39157984756, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11013183019, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨20907839890, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r79757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94085279506 208971104256 :=
  path (face J) hinv route11r79757 (by decide +kernel)

/-- Row (2,11), `t = 79801 + 177147z`: buyer `94137184018 + 208971104256z`. -/
def route11r79801 : Chain :=
  ⟨⟨94137184018, 208971104256⟩, 17,
    [⟨⟨33057776539, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨4412680498, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨88154070706, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨34826299579, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r79801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94137184018 208971104256 :=
  path (face J) hinv route11r79801 (by decide +kernel)

/-- Row (2,11), `t = 79855 + 177147z`: buyer `94200885010 + 208971104256z`. -/
def route11r79855 : Chain :=
  ⟨⟨94200885010, 208971104256⟩, 17,
    [⟨⟨44106861547, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨34849865899, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1225190548, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨33080146354, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨69699731860, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r79855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94200885010 208971104256 :=
  path (face J) hinv route11r79855 (by decide +kernel)

/-- Row (2,11), `t = 79878 + 177147z`: buyer `94228016914 + 208971104256z`. -/
def route11r79878 : Chain :=
  ⟨⟨94228016914, 208971104256⟩, 17,
    [⟨⟨8272418491, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨39217391380, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨69719806900, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r79878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94228016914 208971104256 :=
  path (face J) hinv route11r79878 (by decide +kernel)

/-- Row (2,11), `t = 80215 + 177147z`: buyer `94625558290 + 208971104256z`. -/
def route11r80215 : Chain :=
  ⟨⟨94625558290, 208971104256⟩, 17,
    [⟨⟨66458553931, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨35006974930, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r80215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94625558290 208971104256 :=
  path (face J) hinv route11r80215 (by decide +kernel)

/-- Row (2,11), `t = 80250 + 177147z`: buyer `94666845970 + 208971104256z`. -/
def route11r80250 : Chain :=
  ⟨⟨94666845970, 208971104256⟩, 17,
    [⟨⟨17511124699, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8310943963, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨24932831860, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r80250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94666845970 208971104256 :=
  path (face J) hinv route11r80250 (by decide +kernel)

/-- Row (2,11), `t = 80440 + 177147z`: buyer `94890979090 + 208971104256z`. -/
def route11r80440 : Chain :=
  ⟨⟨94890979090, 208971104256⟩, 17,
    [⟨⟨17552584018, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17552584027, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r80440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94890979090 208971104256 :=
  path (face J) hinv route11r80440 (by decide +kernel)

/-- Row (2,11), `t = 80542 + 177147z`: buyer `95011303186 + 208971104256z`. -/
def route11r80542 : Chain :=
  ⟨⟨95011303186, 208971104256⟩, 17,
    [⟨⟨35149682251, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1390197394, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨6255888274, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨28151497234, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨50047106203, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r80542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95011303186 208971104256 :=
  path (face J) hinv route11r80542 (by decide +kernel)

/-- Row (2,11), `t = 80574 + 177147z`: buyer `95049051922 + 208971104256z`. -/
def route11r80574 : Chain :=
  ⟨⟨95049051922, 208971104256⟩, 17,
    [⟨⟨44503991371, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨440041906, 967458816⟩, false, 14, 14⟩,
     ⟨⟨35163647515, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r80574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95049051922 208971104256 :=
  path (face J) hinv route11r80574 (by decide +kernel)

/-- Row (2,11), `t = 80620 + 177147z`: buyer `95103315730 + 208971104256z`. -/
def route11r80620 : Chain :=
  ⟨⟨95103315730, 208971104256⟩, 17,
    [⟨⟨50095573714, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨17591861035, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨782743339, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨9392920075, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨35183722555, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r80620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95103315730 208971104256 :=
  path (face J) hinv route11r80620 (by decide +kernel)

/-- Row (2,11), `t = 80760 + 177147z`: buyer `95268466450 + 208971104256z`. -/
def route11r80760 : Chain :=
  ⟨⟨95268466450, 208971104256⟩, 17,
    [⟨⟨70489640971, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨826050475, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨33455044459, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r80760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95268466450 208971104256 :=
  path (face J) hinv route11r80760 (by decide +kernel)

/-- Row (2,11), `t = 80812 + 177147z`: buyer `95329808146 + 208971104256z`. -/
def route11r80812 : Chain :=
  ⟨⟨95329808146, 208971104256⟩, 17,
    [⟨⟨19837976626, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨294227803, 644972544⟩, true, 15, 15⟩,
     ⟨⟨70535028043, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r80812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95329808146 208971104256 :=
  path (face J) hinv route11r80812 (by decide +kernel)

/-- Row (2,11), `t = 80835 + 177147z`: buyer `95356940050 + 208971104256z`. -/
def route11r80835 : Chain :=
  ⟨⟨95356940050, 208971104256⟩, 17,
    [⟨⟨79374490930, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨4708984690, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨70555103083, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r80835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95356940050 208971104256 :=
  path (face J) hinv route11r80835 (by decide +kernel)

/-- Row (2,11), `t = 80893 + 177147z`: buyer `95425359634 + 208971104256z`. -/
def route11r80893 : Chain :=
  ⟨⟨95425359634, 208971104256⟩, 17,
    [⟨⟨79431442930, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨33510140020, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨26477147314, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨35302863547, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r80893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95425359634 208971104256 :=
  path (face J) hinv route11r80893 (by decide +kernel)

/-- Row (2,11), `t = 80924 + 177147z`: buyer `95461928722 + 208971104256z`. -/
def route11r80924 : Chain :=
  ⟨⟨95461928722, 208971104256⟩, 17,
    [⟨⟨18856677268, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨19865470708, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨70632784756, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r80924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95461928722 208971104256 :=
  path (face J) hinv route11r80924 (by decide +kernel)

/-- Row (2,11), `t = 81097 + 177147z`: buyer `95666007826 + 208971104256z`. -/
def route11r81097 : Chain :=
  ⟨⟨95666007826, 208971104256⟩, 17,
    [⟨⟨80718194098, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨44792863282, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨39815877844, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨6298996402, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨35391891979, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r81097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95666007826 208971104256 :=
  path (face J) hinv route11r81097 (by decide +kernel)

/-- Row (2,11), `t = 81166 + 177147z`: buyer `95747403538 + 208971104256z`. -/
def route11r81166 : Chain :=
  ⟨⟨95747403538, 208971104256⟩, 17,
    [⟨⟨80786871730, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨59774632651, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨35422004530, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1867957291, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨59774632660, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r81166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95747403538 208971104256 :=
  path (face J) hinv route11r81166 (by decide +kernel)

/-- Row (2,11), `t = 81259 + 177147z`: buyer `95857110802 + 208971104256z`. -/
def route11r81259 : Chain :=
  ⟨⟨95857110802, 208971104256⟩, 17,
    [⟨⟨75738951739, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨59843122354, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨17731295515, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r81259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95857110802 208971104256 :=
  path (face J) hinv route11r81259 (by decide +kernel)

/-- Row (2,11), `t = 81321 + 177147z`: buyer `95930248978 + 208971104256z`. -/
def route11r81321 : Chain :=
  ⟨⟨95930248978, 208971104256⟩, 17,
    [⟨⟨89833173211, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨56847555019, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨42635666260, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨70979297428, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨35489648692, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r81321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95930248978 208971104256 :=
  path (face J) hinv route11r81321 (by decide +kernel)

/-- Row (2,11), `t = 81470 + 177147z`: buyer `96106016530 + 208971104256z`. -/
def route11r81470 : Chain :=
  ⟨⟨96106016530, 208971104256⟩, 17,
    [⟨⟨42713785108, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨16874581780, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨71109348724, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r81470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96106016530 208971104256 :=
  path (face J) hinv route11r81470 (by decide +kernel)

/-- Row (2,11), `t = 81541 + 177147z`: buyer `96189771538 + 208971104256z`. -/
def route11r81541 : Chain :=
  ⟨⟨96189771538, 208971104256⟩, 17,
    [⟨⟨76001794795, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨28500673042, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨4448207467, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17792829874, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10008466804, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r81541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96189771538 208971104256 :=
  path (face J) hinv route11r81541 (by decide +kernel)

/-- Row (2,11), `t = 81594 + 177147z`: buyer `96252292882 + 208971104256z`. -/
def route11r81594 : Chain :=
  ⟨⟨96252292882, 208971104256⟩, 17,
    [⟨⟨33800530834, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨45067374514, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨83552338, 181398528⟩, false, 10, 10⟩,
     ⟨⟨35608789684, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r81594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96252292882 208971104256 :=
  path (face J) hinv route11r81594 (by decide +kernel)

/-- Row (2,11), `t = 81631 + 177147z`: buyer `96295939858 + 208971104256z`. -/
def route11r81631 : Chain :=
  ⟨⟨96295939858, 208971104256⟩, 17,
    [⟨⟨45087810868, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨35624936980, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨71249873995, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r81631_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96295939858 208971104256 :=
  path (face J) hinv route11r81631 (by decide +kernel)

/-- Row (2,11), `t = 81713 + 177147z`: buyer `96392670994 + 208971104256z`. -/
def route11r81713 : Chain :=
  ⟨⟨96392670994, 208971104256⟩, 17,
    [⟨⟨11283275611, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨14280395707, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨71321445874, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r81713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96392670994 208971104256 :=
  path (face J) hinv route11r81713 (by decide +kernel)

/-- Row (2,11), `t = 81718 + 177147z`: buyer `96398569234 + 208971104256z`. -/
def route11r81718 : Chain :=
  ⟨⟨96398569234, 208971104256⟩, 17,
    [⟨⟨76166770708, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨5641983019, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨8915726251, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r81718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96398569234 208971104256 :=
  path (face J) hinv route11r81718 (by decide +kernel)

/-- Row (2,11), `t = 81853 + 177147z`: buyer `96557821714 + 208971104256z`. -/
def route11r81853 : Chain :=
  ⟨⟨96557821714, 208971104256⟩, 17,
    [⟨⟨35721820882, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33907822228, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6697841419, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨40187048491, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r81853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96557821714 208971104256 :=
  path (face J) hinv route11r81853 (by decide +kernel)

/-- Row (2,11), `t = 81861 + 177147z`: buyer `96567258898 + 208971104256z`. -/
def route11r81861 : Chain :=
  ⟨⟨96567258898, 208971104256⟩, 17,
    [⟨⟨35725312171, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨45214848244, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r81861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96567258898 208971104256 :=
  path (face J) hinv route11r81861 (by decide +kernel)

/-- Row (2,11), `t = 81993 + 177147z`: buyer `96722972434 + 208971104256z`. -/
def route11r81993 : Chain :=
  ⟨⟨96722972434, 208971104256⟩, 17,
    [⟨⟨53674378219, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨40255783723, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨209665522, 452984832⟩, true, 24, 24⟩,
     ⟨⟨71565837652, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r81993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96722972434 208971104256 :=
  path (face J) hinv route11r81993 (by decide +kernel)

/-- Row (2,11), `t = 82095 + 177147z`: buyer `96843296530 + 208971104256z`. -/
def route11r82095 : Chain :=
  ⟨⟨96843296530, 208971104256⟩, 17,
    [⟨⟨81711531442, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨71654866075, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨76518160219, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r82095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96843296530 208971104256 :=
  path (face J) hinv route11r82095 (by decide +kernel)

/-- Row (2,11), `t = 82177 + 177147z`: buyer `96940027666 + 208971104256z`. -/
def route11r82177 : Chain :=
  ⟨⟨96940027666, 208971104256⟩, 17,
    [⟨⟨68084079787, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨60519182194, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨71726437963, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r82177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96940027666 208971104256 :=
  path (face J) hinv route11r82177 (by decide +kernel)

/-- Row (2,11), `t = 82189 + 177147z`: buyer `96954183442 + 208971104256z`. -/
def route11r82189 : Chain :=
  ⟨⟨96954183442, 208971104256⟩, 17,
    [⟨⟨76605774571, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨5674501819, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨17934227956, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2522000818, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨35868455947, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r82189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96954183442 208971104256 :=
  path (face J) hinv route11r82189 (by decide +kernel)

/-- Row (2,11), `t = 82266 + 177147z`: buyer `97045016338 + 208971104256z`. -/
def route11r82266 : Chain :=
  ⟨⟨97045016338, 208971104256⟩, 17,
    [⟨⟨30292362955, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨35902059787, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨71804119636, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r82266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97045016338 208971104256 :=
  path (face J) hinv route11r82266 (by decide +kernel)

/-- Row (2,11), `t = 82275 + 177147z`: buyer `97055633170 + 208971104256z`. -/
def route11r82275 : Chain :=
  ⟨⟨97055633170, 208971104256⟩, 17,
    [⟨⟨46063513396, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨35905987540, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30295676692, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨45443515483, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r82275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97055633170 208971104256 :=
  path (face J) hinv route11r82275 (by decide +kernel)

/-- Row (2,11), `t = 82302 + 177147z`: buyer `97087483666 + 208971104256z`. -/
def route11r82302 : Chain :=
  ⟨⟨97087483666, 208971104256⟩, 17,
    [⟨⟨46078629940, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨25570366066, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨45458428564, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨71835541435, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r82302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97087483666 208971104256 :=
  path (face J) hinv route11r82302 (by decide +kernel)

/-- Row (2,11), `t = 82312 + 177147z`: buyer `97099280146 + 208971104256z`. -/
def route11r82312 : Chain :=
  ⟨⟨97099280146, 208971104256⟩, 17,
    [⟨⟨35922134836, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26941601170, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨6393368242, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨40412401714, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r82312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97099280146 208971104256 :=
  path (face J) hinv route11r82312 (by decide +kernel)

/-- Row (2,11), `t = 82413 + 177147z`: buyer `97218424594 + 208971104256z`. -/
def route11r82413 : Chain :=
  ⟨⟨97218424594, 208971104256⟩, 17,
    [⟨⟨28805459122, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨4557113650, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨53949318868, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨80923978162, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨35966212660, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r82413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97218424594 208971104256 :=
  path (face J) hinv route11r82413 (by decide +kernel)

/-- Row (2,11), `t = 82583 + 177147z`: buyer `97418964754 + 208971104256z`. -/
def route11r82583 : Chain :=
  ⟨⟨97418964754, 208971104256⟩, 17,
    [⟨⟨8118247060, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨72080806132, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨237570994, 509607936⟩, false, 21, 21⟩,
     ⟨⟨4505050315, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨21648658834, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r82583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97418964754 208971104256 :=
  path (face J) hinv route11r82583 (by decide +kernel)

/-- Row (2,11), `t = 82626 + 177147z`: buyer `97469689618 + 208971104256z`. -/
def route11r82626 : Chain :=
  ⟨⟨97469689618, 208971104256⟩, 17,
    [⟨⟨54088753204, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3208878676, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨82240050763, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14439954043, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨36059168818, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r82626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97469689618 208971104256 :=
  path (face J) hinv route11r82626 (by decide +kernel)

/-- Row (2,11), `t = 82723 + 177147z`: buyer `97584115474 + 208971104256z`. -/
def route11r82723 : Chain :=
  ⟨⟨97584115474, 208971104256⟩, 17,
    [⟨⟨19275874651, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨36101500939, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨54152253460, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨72203001931, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r82723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97584115474 208971104256 :=
  path (face J) hinv route11r82723 (by decide +kernel)

/-- Row (2,11), `t = 82812 + 177147z`: buyer `97689104146 + 208971104256z`. -/
def route11r82812 : Chain :=
  ⟨⟨97689104146, 208971104256⟩, 17,
    [⟨⟨82425181618, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨72280683595, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1270558891, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨36140342194, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨72280683604, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r82812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97689104146 208971104256 :=
  path (face J) hinv route11r82812 (by decide +kernel)

/-- Row (2,11), `t = 82825 + 177147z`: buyer `97704439570 + 208971104256z`. -/
def route11r82825 : Chain :=
  ⟨⟨97704439570, 208971104256⟩, 17,
    [⟨⟨45747300466, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨60996400660, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨30498200308, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨72292030363, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r82825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97704439570 208971104256 :=
  path (face J) hinv route11r82825 (by decide +kernel)

/-- Row (2,11), `t = 82848 + 177147z`: buyer `97731571474 + 208971104256z`. -/
def route11r82848 : Chain :=
  ⟨⟨97731571474, 208971104256⟩, 17,
    [⟨⟨91520008363, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨11440001044, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨28278811, 60466176⟩, false, 10, 10⟩,
     ⟨⟨72312105403, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r82848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97731571474 208971104256 :=
  path (face J) hinv route11r82848 (by decide +kernel)

/-- Row (2,11), `t = 82858 + 177147z`: buyer `97743367954 + 208971104256z`. -/
def route11r82858 : Chain :=
  ⟨⟨97743367954, 208971104256⟩, 17,
    [⟨⟨36160416820, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨54240625108, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨30510351730, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨40680468946, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r82858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97743367954 208971104256 :=
  path (face J) hinv route11r82858 (by decide +kernel)

/-- Row (2,11), `t = 82950 + 177147z`: buyer `97851895570 + 208971104256z`. -/
def route11r82950 : Chain :=
  ⟨⟨97851895570, 208971104256⟩, 17,
    [⟨⟨51543385291, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨21744865675, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨54300850363, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨72401133835, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r82950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97851895570 208971104256 :=
  path (face J) hinv route11r82950 (by decide +kernel)

/-- Row (2,11), `t = 83031 + 177147z`: buyer `97947447058 + 208971104256z`. -/
def route11r83031 : Chain :=
  ⟨⟨97947447058, 208971104256⟩, 17,
    [⟨⟨46486776628, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨25796858482, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨36235916443, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r83031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97947447058 208971104256 :=
  path (face J) hinv route11r83031 (by decide +kernel)

/-- Row (2,11), `t = 83062 + 177147z`: buyer `97984016146 + 208971104256z`. -/
def route11r83062 : Chain :=
  ⟨⟨97984016146, 208971104256⟩, 17,
    [⟨⟨15292734715, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9062361307, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨907259410, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨72498890548, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r83062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97984016146 208971104256 :=
  path (face J) hinv route11r83062 (by decide +kernel)

/-- Row (2,11), `t = 83098 + 177147z`: buyer `98026483474 + 208971104256z`. -/
def route11r83098 : Chain :=
  ⟨⟨98026483474, 208971104256⟩, 17,
    [⟨⟨58089767986, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨72530312347, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r83098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98026483474 208971104256 :=
  path (face J) hinv route11r83098 (by decide +kernel)

/-- Row (2,11), `t = 83121 + 177147z`: buyer `98053615378 + 208971104256z`. -/
def route11r83121 : Chain :=
  ⟨⟨98053615378, 208971104256⟩, 17,
    [⟨⟨51649641019, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨72550387387, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r83121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98053615378 208971104256 :=
  path (face J) hinv route11r83121 (by decide +kernel)

/-- Row (2,11), `t = 83371 + 177147z`: buyer `98348527378 + 208971104256z`. -/
def route11r83371 : Chain :=
  ⟨⟨98348527378, 208971104256⟩, 17,
    [⟨⟨46048876075, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨9096074299, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨72768594331, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r83371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98348527378 208971104256 :=
  path (face J) hinv route11r83371 (by decide +kernel)

/-- Row (2,11), `t = 83577 + 177147z`: buyer `98591534866 + 208971104256z`. -/
def route11r83577 : Chain :=
  ⟨⟨98591534866, 208971104256⟩, 17,
    [⟨⟨13677824404, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨20516736916, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨854864011, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨36474198427, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r83577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98591534866 208971104256 :=
  path (face J) hinv route11r83577 (by decide +kernel)

/-- Row (2,11), `t = 83644 + 177147z`: buyer `98670571282 + 208971104256z`. -/
def route11r83644 : Chain :=
  ⟨⟨98670571282, 208971104256⟩, 17,
    [⟨⟨27377578603, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨41066367922, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨73006876315, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r83644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98670571282 208971104256 :=
  path (face J) hinv route11r83644 (by decide +kernel)

/-- Row (2,11), `t = 83769 + 177147z`: buyer `98818027282 + 208971104256z`. -/
def route11r83769 : Chain :=
  ⟨⟨98818027282, 208971104256⟩, 17,
    [⟨⟨13709246203, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1829963467, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨73115979796, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨73115979787, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r83769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98818027282 208971104256 :=
  path (face J) hinv route11r83769 (by decide +kernel)

/-- Row (2,11), `t = 83778 + 177147z`: buyer `98828644114 + 208971104256z`. -/
def route11r83778 : Chain :=
  ⟨⟨98828644114, 208971104256⟩, 17,
    [⟨⟨20566078651, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨29282561227, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨6507235828, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨36561917620, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r83778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98828644114 208971104256 :=
  path (face J) hinv route11r83778 (by decide +kernel)

/-- Row (2,11), `t = 83792 + 177147z`: buyer `98845159186 + 208971104256z`. -/
def route11r83792 : Chain :=
  ⟨⟨98845159186, 208971104256⟩, 17,
    [⟨⟨8237096596, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨41139030898, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨73136054827, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r83792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98845159186 208971104256 :=
  path (face J) hinv route11r83792 (by decide +kernel)

/-- Row (2,11), `t = 83850 + 177147z`: buyer `98913578770 + 208971104256z`. -/
def route11r83850 : Chain :=
  ⟨⟨98913578770, 208971104256⟩, 17,
    [⟨⟨36593339419, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r83850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98913578770 208971104256 :=
  path (face J) hinv route11r83850 (by decide +kernel)

/-- Row (2,11), `t = 83917 + 177147z`: buyer `98992615186 + 208971104256z`. -/
def route11r83917 : Chain :=
  ⟨⟨98992615186, 208971104256⟩, 17,
    [⟨⟨83525019058, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨73245158290, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9155644795, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨73245158299, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r83917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98992615186 208971104256 :=
  path (face J) hinv route11r83917 (by decide +kernel)

/-- Row (2,11), `t = 83958 + 177147z`: buyer `99040980754 + 208971104256z`. -/
def route11r83958 : Chain :=
  ⟨⟨99040980754, 208971104256⟩, 17,
    [⟨⟨61830796699, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨34779822868, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18320236075, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7728849586, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨78254602075, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r83958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99040980754 208971104256 :=
  path (face J) hinv route11r83958 (by decide +kernel)

/-- Row (2,11), `t = 84039 + 177147z`: buyer `99136532242 + 208971104256z`. -/
def route11r84039 : Chain :=
  ⟨⟨99136532242, 208971104256⟩, 17,
    [⟨⟨52220066347, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨725278699, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨73351643284, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨78330099547, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r84039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99136532242 208971104256 :=
  path (face J) hinv route11r84039 (by decide +kernel)

/-- Row (2,11), `t = 84048 + 177147z`: buyer `99147149074 + 208971104256z`. -/
def route11r84048 : Chain :=
  ⟨⟨99147149074, 208971104256⟩, 17,
    [⟨⟨36679749355, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7737134635, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨46422807796, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r84048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99147149074 208971104256 :=
  path (face J) hinv route11r84048 (by decide +kernel)

/-- Row (2,11), `t = 84100 + 177147z`: buyer `99208490770 + 208971104256z`. -/
def route11r84100 : Chain :=
  ⟨⟨99208490770, 208971104256⟩, 17,
    [⟨⟨19596738907, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨4650398002, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨18351221419, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11612882251, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨61935372379, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r84100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99208490770 208971104256 :=
  path (face J) hinv route11r84100 (by decide +kernel)

/-- Row (2,11), `t = 84154 + 177147z`: buyer `99272191762 + 208971104256z`. -/
def route11r84154 : Chain :=
  ⟨⟨99272191762, 208971104256⟩, 17,
    [⟨⟨83760911794, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨46481355442, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨36726009202, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨61975142164, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨73452018484, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r84154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99272191762 208971104256 :=
  path (face J) hinv route11r84154 (by decide +kernel)

/-- Row (2,11), `t = 84268 + 177147z`: buyer `99406671634 + 208971104256z`. -/
def route11r84268 : Chain :=
  ⟨⟨99406671634, 208971104256⟩, 17,
    [⟨⟨83874379186, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨18387880210, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13090590514, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3272647627, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨82745460955, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r84268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99406671634 208971104256 :=
  path (face J) hinv route11r84268 (by decide +kernel)

/-- Row (2,11), `t = 84278 + 177147z`: buyer `99418468114 + 208971104256z`. -/
def route11r84278 : Chain :=
  ⟨⟨99418468114, 208971104256⟩, 17,
    [⟨⟨88371971659, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨5818730644, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨36780124564, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r84278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99418468114 208971104256 :=
  path (face J) hinv route11r84278 (by decide +kernel)

/-- Row (2,11), `t = 84292 + 177147z`: buyer `99434983186 + 208971104256z`. -/
def route11r84292 : Chain :=
  ⟨⟨99434983186, 208971104256⟩, 17,
    [⟨⟨39282956299, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4661014834, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨19641478132, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨41384513323, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨73572468715, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r84292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99434983186 208971104256 :=
  path (face J) hinv route11r84292 (by decide +kernel)

/-- Row (2,11), `t = 84327 + 177147z`: buyer `99476270866 + 208971104256z`. -/
def route11r84327 : Chain :=
  ⟨⟨99476270866, 208971104256⟩, 17,
    [⟨⟨83933103538, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨82803394891, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨36801508843, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r84327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99476270866 208971104256 :=
  path (face J) hinv route11r84327 (by decide +kernel)

/-- Row (2,11), `t = 84427 + 177147z`: buyer `99594235666 + 208971104256z`. -/
def route11r84427 : Chain :=
  ⟨⟨99594235666, 208971104256⟩, 17,
    [⟨⟨26230580587, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨69948215083, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨6557645170, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨73690300468, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r84427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99594235666 208971104256 :=
  path (face J) hinv route11r84427 (by decide +kernel)

/-- Row (2,11), `t = 84444 + 177147z`: buyer `99614289682 + 208971104256z`. -/
def route11r84444 : Chain :=
  ⟨⟨99614289682, 208971104256⟩, 17,
    [⟨⟨73705138507, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17490574891, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨36852569236, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11660383243, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨78707586907, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r84444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99614289682 208971104256 :=
  path (face J) hinv route11r84444 (by decide +kernel)

/-- Row (2,11), `t = 84525 + 177147z`: buyer `99709841170 + 208971104256z`. -/
def route11r84525 : Chain :=
  ⟨⟨99709841170, 208971104256⟩, 17,
    [⟨⟨52522056235, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨9221979691, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨70029408340, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨78783084379, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r84525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99709841170 208971104256 :=
  path (face J) hinv route11r84525 (by decide +kernel)

/-- Row (2,11), `t = 84624 + 177147z`: buyer `99826626322 + 208971104256z`. -/
def route11r84624 : Chain :=
  ⟨⟨99826626322, 208971104256⟩, 17,
    [⟨⟨18465561874, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨55396685611, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨8763928795, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨26291786356, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r84624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99826626322 208971104256 :=
  path (face J) hinv route11r84624 (by decide +kernel)

/-- Row (2,11), `t = 84838 + 177147z`: buyer `100079070994 + 208971104256z`. -/
def route11r84838 : Chain :=
  ⟨⟨100079070994, 208971104256⟩, 17,
    [⟨⟨83305161739, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨549130699, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨74049032683, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r84838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100079070994 208971104256 :=
  path (face J) hinv route11r84838 (by decide +kernel)

/-- Row (2,11), `t = 84916 + 177147z`: buyer `100171083538 + 208971104256z`. -/
def route11r84916 : Chain :=
  ⟨⟨100171083538, 208971104256⟩, 17,
    [⟨⟨35176676779, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨824453362, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1465694866, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨37058556619, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨52765015195, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r84916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100171083538 208971104256 :=
  path (face J) hinv route11r84916 (by decide +kernel)

/-- Row (2,11), `t = 84922 + 177147z`: buyer `100178161426 + 208971104256z`. -/
def route11r84922 : Chain :=
  ⟨⟨100178161426, 208971104256⟩, 17,
    [⟨⟨26384371723, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2198697643, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨18530587540, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27795881332, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r84922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100178161426 208971104256 :=
  path (face J) hinv route11r84922 (by decide +kernel)

/-- Row (2,11), `t = 85009 + 177147z`: buyer `100280790802 + 208971104256z`. -/
def route11r85009 : Chain :=
  ⟨⟨100280790802, 208971104256⟩, 17,
    [⟨⟨39617102539, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨74198286235, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r85009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100280790802 208971104256 :=
  path (face J) hinv route11r85009 (by decide +kernel)

/-- Row (2,11), `t = 85111 + 177147z`: buyer `100401114898 + 208971104256z`. -/
def route11r85111 : Chain :=
  ⟨⟨100401114898, 208971104256⟩, 17,
    [⟨⟨83573228971, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨1101795499, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨74287314667, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r85111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100401114898 208971104256 :=
  path (face J) hinv route11r85111 (by decide +kernel)

/-- Row (2,11), `t = 85416 + 177147z`: buyer `100760907538 + 208971104256z`. -/
def route11r85416 : Chain :=
  ⟨⟨100760907538, 208971104256⟩, 17,
    [⟨⟨20968179499, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨37276763563, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨79613556571, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r85416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100760907538 208971104256 :=
  path (face J) hinv route11r85416 (by decide +kernel)

/-- Row (2,11), `t = 85821 + 177147z`: buyer `101238664978 + 208971104256z`. -/
def route11r85821 : Chain :=
  ⟨⟨101238664978, 208971104256⟩, 17,
    [⟨⟨47402100082, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨5266900018, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨37453511188, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨79991043931, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r85821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101238664978 208971104256 :=
  path (face J) hinv route11r85821 (by decide +kernel)

/-- Row (2,11), `t = 86082 + 177147z`: buyer `101546553106 + 208971104256z`. -/
def route11r86082 : Chain :=
  ⟨⟨101546553106, 208971104256⟩, 17,
    [⟨⟨75134830411, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨47546259220, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨21131671051, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨26744771188, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r86082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101546553106 208971104256 :=
  path (face J) hinv route11r86082 (by decide +kernel)

/-- Row (2,11), `t = 86307 + 177147z`: buyer `101811973906 + 208971104256z`. -/
def route11r86307 : Chain :=
  ⟨⟨101811973906, 208971104256⟩, 17,
    [⟨⟨14124603124, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨17876450836, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨37665608338, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨80444028763, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r86307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101811973906 208971104256 :=
  path (face J) hinv route11r86307 (by decide +kernel)

/-- Row (2,11), `t = 86328 + 177147z`: buyer `101836746514 + 208971104256z`. -/
def route11r86328 : Chain :=
  ⟨⟨101836746514, 208971104256⟩, 17,
    [⟨⟨11920533652, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨17880800500, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨75349546075, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r86328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101836746514 208971104256 :=
  path (face J) hinv route11r86328 (by decide +kernel)

/-- Row (2,11), `t = 86402 + 177147z`: buyer `101924040466 + 208971104256z`. -/
def route11r86402 : Chain :=
  ⟨⟨101924040466, 208971104256⟩, 17,
    [⟨⟨8493670036, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨37707067666, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r86402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101924040466 208971104256 :=
  path (face J) hinv route11r86402 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row11A
