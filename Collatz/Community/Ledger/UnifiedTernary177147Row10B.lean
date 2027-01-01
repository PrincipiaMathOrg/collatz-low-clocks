import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,10) part B: 989 of 1979 new classes

Formalizes part B of the 1979 new exact face-price Bottom-helper
paths of n-2a6741386f on row (2,10) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 989 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 5668 mod-59049
classes, whose 17004 lifts are excluded; parents 3649, 6897, 8548, 16175, 23091, 30013, 32502, 35316, 37969, 51239, 57495, 58790, 58860 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row10B
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,10), `t = 89786 + 177147z`: buyer `52958326546 + 104485552128z`. -/
def route10r89786 : Chain :=
  ⟨⟨52958326546, 104485552128⟩, 16,
    [⟨⟨39184145236, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8265405682, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨3922839028, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨6199054228, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨11768517010, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r89786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52958326546 104485552128 :=
  path (face J) hinv route10r89786 (by decide +kernel)

/-- Row (2,10), `t = 89807 + 177147z`: buyer `52970712850 + 104485552128z`. -/
def route10r89807 : Chain :=
  ⟨⟨52970712850, 104485552128⟩, 16,
    [⟨⟨19596654964, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨153098866, 301989888⟩, false, 25, 25⟩,
     ⟨⟨49604032882, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r89807_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52970712850 104485552128 :=
  path (face J) hinv route10r89807 (by decide +kernel)

/-- Row (2,10), `t = 89997 + 177147z`: buyer `53082779410 + 104485552128z`. -/
def route10r89997 : Chain :=
  ⟨⟨53082779410, 104485552128⟩, 16,
    [⟨⟨44788595122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6990324859, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨19638114283, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r89997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53082779410 104485552128 :=
  path (face J) hinv route10r89997 (by decide +kernel)

/-- Row (2,10), `t = 90135 + 177147z`: buyer `53164175122 + 104485552128z`. -/
def route10r90135 : Chain :=
  ⟨⟨53164175122, 104485552128⟩, 16,
    [⟨⟨19668226843, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r90135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53164175122 104485552128 :=
  path (face J) hinv route10r90135 (by decide +kernel)

/-- Row (2,10), `t = 90144 + 177147z`: buyer `53169483538 + 104485552128z`. -/
def route10r90144 : Chain :=
  ⟨⟨53169483538, 104485552128⟩, 16,
    [⟨⟨18671313835, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4917547675, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r90144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53169483538 104485552128 :=
  path (face J) hinv route10r90144 (by decide +kernel)

/-- Row (2,10), `t = 90151 + 177147z`: buyer `53173612306 + 104485552128z`. -/
def route10r90151 : Chain :=
  ⟨⟨53173612306, 104485552128⟩, 16,
    [⟨⟨44865235378, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39343436299, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21006859186, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨14004572788, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r90151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53173612306 104485552128 :=
  path (face J) hinv route10r90151 (by decide +kernel)

/-- Row (2,10), `t = 90214 + 177147z`: buyer `53210771218 + 104485552128z`. -/
def route10r90214 : Chain :=
  ⟨⟨53210771218, 104485552128⟩, 16,
    [⟨⟨44292296683, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨2768268466, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨4152402955, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8110162, 15925248⟩, true, 16, 16⟩,
     ⟨⟨9842732596, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r90214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53210771218 104485552128 :=
  path (face J) hinv route10r90214 (by decide +kernel)

/-- Row (2,10), `t = 90229 + 177147z`: buyer `53219618578 + 104485552128z`. -/
def route10r90229 : Chain :=
  ⟨⟨53219618578, 104485552128⟩, 16,
    [⟨⟨44904053170, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12459279700, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10266130, 20155392⟩, false, 10, 10⟩,
     ⟨⟨2076546610, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨39377476594, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r90229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53219618578 104485552128 :=
  path (face J) hinv route10r90229 (by decide +kernel)

/-- Row (2,10), `t = 90269 + 177147z`: buyer `53243211538 + 104485552128z`. -/
def route10r90269 : Chain :=
  ⟨⟨53243211538, 104485552128⟩, 16,
    [⟨⟨47327299147, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨39394933147, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r90269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53243211538 104485552128 :=
  path (face J) hinv route10r90269 (by decide +kernel)

/-- Row (2,10), `t = 90299 + 177147z`: buyer `53260906258 + 104485552128z`. -/
def route10r90299 : Chain :=
  ⟨⟨53260906258, 104485552128⟩, 16,
    [⟨⟨44334028756, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2463001588, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2770876747, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨11835756946, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r90299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53260906258 104485552128 :=
  path (face J) hinv route10r90299 (by decide +kernel)

/-- Row (2,10), `t = 90407 + 177147z`: buyer `53324607250 + 104485552128z`. -/
def route10r90407 : Chain :=
  ⟨⟨53324607250, 104485552128⟩, 16,
    [⟨⟨44992637362, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39455158258, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨42133023154, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨47399651092, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3120964651, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨11849912722, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r90407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53324607250 104485552128 :=
  path (face J) hinv route10r90407 (by decide +kernel)

/-- Row (2,10), `t = 90442 + 177147z`: buyer `53345251090 + 104485552128z`. -/
def route10r90442 : Chain :=
  ⟨⟨53345251090, 104485552128⟩, 16,
    [⟨⟨45010055602, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19735216372, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4683259378, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨18733037419, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r90442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53345251090 104485552128 :=
  path (face J) hinv route10r90442 (by decide +kernel)

/-- Row (2,10), `t = 90605 + 177147z`: buyer `53441392402 + 104485552128z`. -/
def route10r90605 : Chain :=
  ⟨⟨53441392402, 104485552128⟩, 16,
    [⟨⟨44484264244, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨19770784210, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11875864978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r90605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53441392402 104485552128 :=
  path (face J) hinv route10r90605 (by decide +kernel)

/-- Row (2,10), `t = 90628 + 177147z`: buyer `53454958354 + 104485552128z`. -/
def route10r90628 : Chain :=
  ⟨⟨53454958354, 104485552128⟩, 16,
    [⟨⟨45102621106, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39551605723, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1853981515, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨7415926075, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r90628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53454958354 104485552128 :=
  path (face J) hinv route10r90628 (by decide +kernel)

/-- Row (2,10), `t = 90749 + 177147z`: buyer `53526327058 + 104485552128z`. -/
def route10r90749 : Chain :=
  ⟨⟨53526327058, 104485552128⟩, 16,
    [⟨⟨45162838450, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4950551476, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨232057099, 452984832⟩, false, 24, 24⟩,
     ⟨⟨110136475, 214990848⟩, false, 15, 15⟩,
     ⟨⟨11894739346, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r90749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53526327058 104485552128 :=
  path (face J) hinv route10r90749 (by decide +kernel)

/-- Row (2,10), `t = 90810 + 177147z`: buyer `53562306322 + 104485552128z`. -/
def route10r90810 : Chain :=
  ⟨⟨53562306322, 104485552128⟩, 16,
    [⟨⟨19815516532, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨154808722, 301989888⟩, false, 25, 25⟩,
     ⟨⟨12539506555, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r90810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53562306322 104485552128 :=
  path (face J) hinv route10r90810 (by decide +kernel)

/-- Row (2,10), `t = 90838 + 177147z`: buyer `53578821394 + 104485552128z`. -/
def route10r90838 : Chain :=
  ⟨⟨53578821394, 104485552128⟩, 16,
    [⟨⟨28222589044, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨18815059378, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨19821626155, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨39643252651, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r90838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53578821394 104485552128 :=
  path (face J) hinv route10r90838 (by decide +kernel)

/-- Row (2,10), `t = 91088 + 177147z`: buyer `53726277394 + 104485552128z`. -/
def route10r91088 : Chain :=
  ⟨⟨53726277394, 104485552128⟩, 16,
    [⟨⟨47756691019, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨39752356123, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r91088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53726277394 104485552128 :=
  path (face J) hinv route10r91088 (by decide +kernel)

/-- Row (2,10), `t = 91325 + 177147z`: buyer `53866065682 + 104485552128z`. -/
def route10r91325 : Chain :=
  ⟨⟨53866065682, 104485552128⟩, 16,
    [⟨⟨19927893106, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4488838804, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨9457964884, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨19460827, 37748736⟩, true, 22, 22⟩,
     ⟨⟨14945919499, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨11970236818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r91325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53866065682 104485552128 :=
  path (face J) hinv route10r91325 (by decide +kernel)

/-- Row (2,10), `t = 91335 + 177147z`: buyer `53871963922 + 104485552128z`. -/
def route10r91335 : Chain :=
  ⟨⟨53871963922, 104485552128⟩, 16,
    [⟨⟨45454469554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39860150347, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39860150356, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r91335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53871963922 104485552128 :=
  path (face J) hinv route10r91335 (by decide +kernel)

/-- Row (2,10), `t = 91361 + 177147z`: buyer `53887299346 + 104485552128z`. -/
def route10r91361 : Chain :=
  ⟨⟨53887299346, 104485552128⟩, 16,
    [⟨⟨45467408818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39871497106, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1576948852, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨591355819, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨11974955410, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r91361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53887299346 104485552128 :=
  path (face J) hinv route10r91361 (by decide +kernel)

/-- Row (2,10), `t = 91370 + 177147z`: buyer `53892607762 + 104485552128z`. -/
def route10r91370 : Chain :=
  ⟨⟨53892607762, 104485552128⟩, 16,
    [⟨⟨45471887794, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16822444852, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4984428052, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨12616833556, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨11976135058, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r91370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53892607762 104485552128 :=
  path (face J) hinv route10r91370 (by decide +kernel)

/-- Row (2,10), `t = 91424 + 177147z`: buyer `53924458258 + 104485552128z`. -/
def route10r91424 : Chain :=
  ⟨⟨53924458258, 104485552128⟩, 16,
    [⟨⟨39898991188, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14962121650, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨5610795508, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11983212946, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r91424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53924458258 104485552128 :=
  path (face J) hinv route10r91424 (by decide +kernel)

/-- Row (2,10), `t = 91513 + 177147z`: buyer `53976952594 + 104485552128z`. -/
def route10r91513 : Chain :=
  ⟨⟨53976952594, 104485552128⟩, 16,
    [⟨⟨45543053746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39937832020, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14216152276, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨526524139, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨14216152123, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r91513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53976952594 104485552128 :=
  path (face J) hinv route10r91513 (by decide +kernel)

/-- Row (2,10), `t = 91551 + 177147z`: buyer `53999365906 + 104485552128z`. -/
def route10r91551 : Chain :=
  ⟨⟨53999365906, 104485552128⟩, 16,
    [⟨⟨45561964978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28444110427, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨16855769044, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨29965811572, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨2497151026, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨14982905908, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r91551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53999365906 104485552128 :=
  path (face J) hinv route10r91551 (by decide +kernel)

/-- Row (2,10), `t = 91562 + 177147z`: buyer `54005853970 + 104485552128z`. -/
def route10r91562 : Chain :=
  ⟨⟨54005853970, 104485552128⟩, 16,
    [⟨⟨45567439282, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18965018674, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8428897234, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨18965018836, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨39959216308, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r91562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54005853970 104485552128 :=
  path (face J) hinv route10r91562 (by decide +kernel)

/-- Row (2,10), `t = 91746 + 177147z`: buyer `54114381586 + 104485552128z`. -/
def route10r91746 : Chain :=
  ⟨⟨54114381586, 104485552128⟩, 16,
    [⟨⟨50675013019, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6334376626, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨40039516459, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r91746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54114381586 104485552128 :=
  path (face J) hinv route10r91746 (by decide +kernel)

/-- Row (2,10), `t = 91810 + 177147z`: buyer `54152130322 + 104485552128z`. -/
def route10r91810 : Chain :=
  ⟨⟨54152130322, 104485552128⟩, 16,
    [⟨⟨28524578932, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨50710362571, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨50710362580, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨40067446996, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20033723476, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r91810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54152130322 104485552128 :=
  path (face J) hinv route10r91810 (by decide +kernel)

/-- Row (2,10), `t = 91835 + 177147z`: buyer `54166875922 + 104485552128z`. -/
def route10r91835 : Chain :=
  ⟨⟨54166875922, 104485552128⟩, 16,
    [⟨⟨48148334155, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨15029383915, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨11272038292, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨40078357300, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r91835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54166875922 104485552128 :=
  path (face J) hinv route10r91835 (by decide +kernel)

/-- Row (2,10), `t = 91973 + 177147z`: buyer `54248271634 + 104485552128z`. -/
def route10r91973 : Chain :=
  ⟨⟨54248271634, 104485552128⟩, 16,
    [⟨⟨40138582420, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6350049172, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨12055171474, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r91973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54248271634 104485552128 :=
  path (face J) hinv route10r91973 (by decide +kernel)

/-- Row (2,10), `t = 92144 + 177147z`: buyer `54349131538 + 104485552128z`. -/
def route10r92144 : Chain :=
  ⟨⟨54349131538, 104485552128⟩, 16,
    [⟨⟨20106604594, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9542783035, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨33929895115, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨12077584786, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r92144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54349131538 104485552128 :=
  path (face J) hinv route10r92144 (by decide +kernel)

/-- Row (2,10), `t = 92186 + 177147z`: buyer `54373904146 + 104485552128z`. -/
def route10r92186 : Chain :=
  ⟨⟨54373904146, 104485552128⟩, 16,
    [⟨⟨48332359243, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨10057884436, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5028942322, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨28641398068, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r92186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54373904146 104485552128 :=
  path (face J) hinv route10r92186 (by decide +kernel)

/-- Row (2,10), `t = 92232 + 177147z`: buyer `54401036050 + 104485552128z`. -/
def route10r92232 : Chain :=
  ⟨⟨54401036050, 104485552128⟩, 16,
    [⟨⟨28655689771, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨8490574747, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨10062903403, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r92232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54401036050 104485552128 :=
  path (face J) hinv route10r92232 (by decide +kernel)

/-- Row (2,10), `t = 92328 + 177147z`: buyer `54457659154 + 104485552128z`. -/
def route10r92328 : Chain :=
  ⟨⟨54457659154, 104485552128⟩, 16,
    [⟨⟨20146754674, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19123677298, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5036688667, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r92328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54457659154 104485552128 :=
  path (face J) hinv route10r92328 (by decide +kernel)

/-- Row (2,10), `t = 92387 + 177147z`: buyer `54492458770 + 104485552128z`. -/
def route10r92387 : Chain :=
  ⟨⟨54492458770, 104485552128⟩, 16,
    [⟨⟨22679582491, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5039907220, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨132888178, 254803968⟩, false, 20, 20⟩,
     ⟨⟨12109435282, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r92387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54492458770 104485552128 :=
  path (face J) hinv route10r92387 (by decide +kernel)

/-- Row (2,10), `t = 92654 + 177147z`: buyer `54649941778 + 104485552128z`. -/
def route10r92654 : Chain :=
  ⟨⟨54649941778, 104485552128⟩, 16,
    [⟨⟨48577726027, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨6397066747, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨2527236244, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨40435780276, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r92654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54649941778 104485552128 :=
  path (face J) hinv route10r92654 (by decide +kernel)

/-- Row (2,10), `t = 92792 + 177147z`: buyer `54731337490 + 104485552128z`. -/
def route10r92792 : Chain :=
  ⟨⟨54731337490, 104485552128⟩, 16,
    [⟨⟨40496005387, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1351390996, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨237281275, 452984832⟩, true, 24, 24⟩,
     ⟨⟨12162519442, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r92792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54731337490 104485552128 :=
  path (face J) hinv route10r92792 (by decide +kernel)

/-- Row (2,10), `t = 92963 + 177147z`: buyer `54832197394 + 104485552128z`. -/
def route10r92963 : Chain :=
  ⟨⟨54832197394, 104485552128⟩, 16,
    [⟨⟨20285316082, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1523116594, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨21662102674, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨12184932754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r92963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54832197394 104485552128 :=
  path (face J) hinv route10r92963 (by decide +kernel)

/-- Row (2,10), `t = 92991 + 177147z`: buyer `54848712466 + 104485552128z`. -/
def route10r92991 : Chain :=
  ⟨⟨54848712466, 104485552128⟩, 16,
    [⟨⟨46278601138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22827854107, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨20291425876, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨40582851796, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨19261001908, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r92991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54848712466 104485552128 :=
  path (face J) hinv route10r92991 (by decide +kernel)

/-- Row (2,10), `t = 92997 + 177147z`: buyer `54852251410 + 104485552128z`. -/
def route10r92997 : Chain :=
  ⟨⟨54852251410, 104485552128⟩, 16,
    [⟨⟨34243990516, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨20292735115, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12841496443, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r92997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54852251410 104485552128 :=
  path (face J) hinv route10r92997 (by decide +kernel)

/-- Row (2,10), `t = 93049 + 177147z`: buyer `54882922258 + 104485552128z`. -/
def route10r93049 : Chain :=
  ⟨⟨54882922258, 104485552128⟩, 16,
    [⟨⟨26047949428, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨25697353627, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨20304081874, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19273015243, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨45684184276, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨22842092116, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r93049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54882922258 104485552128 :=
  path (face J) hinv route10r93049 (by decide +kernel)

/-- Row (2,10), `t = 93154 + 177147z`: buyer `54944853778 + 104485552128z`. -/
def route10r93154 : Chain :=
  ⟨⟨54944853778, 104485552128⟩, 16,
    [⟨⟨46359720370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14471072596, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2858483476, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨40653987220, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r93154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 54944853778 104485552128 :=
  path (face J) hinv route10r93154 (by decide +kernel)

/-- Row (2,10), `t = 93324 + 177147z`: buyer `55045123858 + 104485552128z`. -/
def route10r93324 : Chain :=
  ⟨⟨55045123858, 104485552128⟩, 16,
    [⟨⟨46444323250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16309666324, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨10182044395, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12886649938, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r93324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55045123858 104485552128 :=
  path (face J) hinv route10r93324 (by decide +kernel)

/-- Row (2,10), `t = 93341 + 177147z`: buyer `55055150866 + 104485552128z`. -/
def route10r93341 : Chain :=
  ⟨⟨55055150866, 104485552128⟩, 16,
    [⟨⟨40735596619, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨201390580, 382205952⟩, false, 19, 19⟩,
     ⟨⟨12234477970, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r93341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55055150866 104485552128 :=
  path (face J) hinv route10r93341 (by decide +kernel)

/-- Row (2,10), `t = 93545 + 177147z`: buyer `55175474962 + 104485552128z`. -/
def route10r93545 : Chain :=
  ⟨⟨55175474962, 104485552128⟩, 16,
    [⟨⟨40824625051, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r93545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55175474962 104485552128 :=
  path (face J) hinv route10r93545 (by decide +kernel)

/-- Row (2,10), `t = 93723 + 177147z`: buyer `55280463634 + 104485552128z`. -/
def route10r93723 : Chain :=
  ⟨⟨55280463634, 104485552128⟩, 16,
    [⟨⟨46642891186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨40902306715, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3235436308, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨5112788338, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨38825236459, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r93723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55280463634 104485552128 :=
  path (face J) hinv route10r93723 (by decide +kernel)

/-- Row (2,10), `t = 93908 + 177147z`: buyer `55389581074 + 104485552128z`. -/
def route10r93908 : Chain :=
  ⟨⟨55389581074, 104485552128⟩, 16,
    [⟨⟨46734959026, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9858155419, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨20491521643, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29176404850, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨12308795794, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r93908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55389581074 104485552128 :=
  path (face J) hinv route10r93908 (by decide +kernel)

/-- Row (2,10), `t = 94088 + 177147z`: buyer `55495749394 + 104485552128z`. -/
def route10r94088 : Chain :=
  ⟨⟨55495749394, 104485552128⟩, 16,
    [⟨⟨26338802932, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨41061597787, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1541548594, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨23097148786, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5481061588, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨12992145940, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨12332388754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r94088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55495749394 104485552128 :=
  path (face J) hinv route10r94088 (by decide +kernel)

/-- Row (2,10), `t = 94365 + 177147z`: buyer `55659130642 + 104485552128z`. -/
def route10r94365 : Chain :=
  ⟨⟨55659130642, 104485552128⟩, 16,
    [⟨⟨46962391474, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46330294987, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20591242219, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10295621524, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨46330294996, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r94365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55659130642 104485552128 :=
  path (face J) hinv route10r94365 (by decide +kernel)

/-- Row (2,10), `t = 94430 + 177147z`: buyer `55697469202 + 104485552128z`. -/
def route10r94430 : Chain :=
  ⟨⟨55697469202, 104485552128⟩, 16,
    [⟨⟨41210851339, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9779528251, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨46362207979, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨12377215378, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r94430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55697469202 104485552128 :=
  path (face J) hinv route10r94430 (by decide +kernel)

/-- Row (2,10), `t = 94522 + 177147z`: buyer `55751733010 + 104485552128z`. -/
def route10r94522 : Chain :=
  ⟨⟨55751733010, 104485552128⟩, 16,
    [⟨⟨26460295156, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨52208298667, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨725115259, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨20625500692, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨52208298676, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r94522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55751733010 104485552128 :=
  path (face J) hinv route10r94522 (by decide +kernel)

/-- Row (2,10), `t = 94529 + 177147z`: buyer `55755861778 + 104485552128z`. -/
def route10r94529 : Chain :=
  ⟨⟨55755861778, 104485552128⟩, 16,
    [⟨⟨30940542235, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1548773938, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨8702027515, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨41254056379, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨12390191506, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r94529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55755861778 104485552128 :=
  path (face J) hinv route10r94529 (by decide +kernel)

/-- Row (2,10), `t = 94592 + 177147z`: buyer `55793020690 + 104485552128z`. -/
def route10r94592 : Chain :=
  ⟨⟨55793020690, 104485552128⟩, 16,
    [⟨⟨20640775195, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12398449042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r94592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55793020690 104485552128 :=
  path (face J) hinv route10r94592 (by decide +kernel)

/-- Row (2,10), `t = 94616 + 177147z`: buyer `55807176466 + 104485552128z`. -/
def route10r94616 : Chain :=
  ⟨⟨55807176466, 104485552128⟩, 16,
    [⟨⟨49606379083, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨10323006130, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨816565915, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨34840145620, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨29396372788, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r94616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55807176466 104485552128 :=
  path (face J) hinv route10r94616 (by decide +kernel)

/-- Row (2,10), `t = 94637 + 177147z`: buyer `55819562770 + 104485552128z`. -/
def route10r94637 : Chain :=
  ⟨⟨55819562770, 104485552128⟩, 16,
    [⟨⟨41301189019, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨12404347282, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r94637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55819562770 104485552128 :=
  path (face J) hinv route10r94637 (by decide +kernel)

/-- Row (2,10), `t = 94888 + 177147z`: buyer `55967608594 + 104485552128z`. -/
def route10r94888 : Chain :=
  ⟨⟨55967608594, 104485552128⟩, 16,
    [⟨⟨47222669746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34940302507, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨970563979, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨10352682226, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r94888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 55967608594 104485552128 :=
  path (face J) hinv route10r94888 (by decide +kernel)

/-- Row (2,10), `t = 94959 + 177147z`: buyer `56009486098 + 104485552128z`. -/
def route10r94959 : Chain :=
  ⟨⟨56009486098, 104485552128⟩, 16,
    [⟨⟨47258003890, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34966446427, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10360428571, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨971290162, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨41441714290, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r94959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56009486098 104485552128 :=
  path (face J) hinv route10r94959 (by decide +kernel)

/-- Row (2,10), `t = 95002 + 177147z`: buyer `56034848530 + 104485552128z`. -/
def route10r95002 : Chain :=
  ⟨⟨56034848530, 104485552128⟩, 16,
    [⟨⟨41460480091, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3886919947, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨13118355028, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r95002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56034848530 104485552128 :=
  path (face J) hinv route10r95002 (by decide +kernel)

/-- Row (2,10), `t = 95091 + 177147z`: buyer `56087342866 + 104485552128z`. -/
def route10r95091 : Chain :=
  ⟨⟨56087342866, 104485552128⟩, 16,
    [⟨⟨33236943922, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨41499320923, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r95091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56087342866 104485552128 :=
  path (face J) hinv route10r95091 (by decide +kernel)

/-- Row (2,10), `t = 95178 + 177147z`: buyer `56138657554 + 104485552128z`. -/
def route10r95178 : Chain :=
  ⟨⟨56138657554, 104485552128⟩, 16,
    [⟨⟨20768644468, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨205354027, 382205952⟩, false, 19, 19⟩,
     ⟨⟨19713986740, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r95178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56138657554 104485552128 :=
  path (face J) hinv route10r95178 (by decide +kernel)

/-- Row (2,10), `t = 95490 + 177147z`: buyer `56322682642 + 104485552128z`. -/
def route10r95490 : Chain :=
  ⟨⟨56322682642, 104485552128⟩, 16,
    [⟨⟨47522263474, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26371480114, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨28161341362, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨15627543796, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨10418362516, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r95490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56322682642 104485552128 :=
  path (face J) hinv route10r95490 (by decide +kernel)

/-- Row (2,10), `t = 95730 + 177147z`: buyer `56464240402 + 104485552128z`. -/
def route10r95730 : Chain :=
  ⟨⟨56464240402, 104485552128⟩, 16,
    [⟨⟨44613720811, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨9914160178, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨734382235, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨20889094699, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r95730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56464240402 104485552128 :=
  path (face J) hinv route10r95730 (by decide +kernel)

/-- Row (2,10), `t = 95789 + 177147z`: buyer `56499040018 + 104485552128z`. -/
def route10r95789 : Chain :=
  ⟨⟨56499040018, 104485552128⟩, 16,
    [⟨⟨47671065010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨41803937812, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨734834827, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨12555342226, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r95789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56499040018 104485552128 :=
  path (face J) hinv route10r95789 (by decide +kernel)

/-- Row (2,10), `t = 95907 + 177147z`: buyer `56568639250 + 104485552128z`. -/
def route10r95907 : Chain :=
  ⟨⟨56568639250, 104485552128⟩, 16,
    [⟨⟨47729789362, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨41855434651, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17657761492, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨20927717227, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨19864981684, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r95907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56568639250 104485552128 :=
  path (face J) hinv route10r95907 (by decide +kernel)

/-- Row (2,10), `t = 95910 + 177147z`: buyer `56570408722 + 104485552128z`. -/
def route10r95910 : Chain :=
  ⟨⟨56570408722, 104485552128⟩, 16,
    [⟨⟨47731282354, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨47088836875, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20928371860, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨41856743899, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r95910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56570408722 104485552128 :=
  path (face J) hinv route10r95910 (by decide +kernel)

/-- Row (2,10), `t = 96097 + 177147z`: buyer `56680705810 + 104485552128z`. -/
def route10r96097 : Chain :=
  ⟨⟨56680705810, 104485552128⟩, 16,
    [⟨⟨41938353298, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23590323730, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r96097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56680705810 104485552128 :=
  path (face J) hinv route10r96097 (by decide +kernel)

/-- Row (2,10), `t = 96120 + 177147z`: buyer `56694271762 + 104485552128z`. -/
def route10r96120 : Chain :=
  ⟨⟨56694271762, 104485552128⟩, 16,
    [⟨⟨53090932123, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6636366514, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨10487097739, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨368687035, 679477248⟩, true, 23, 23⟩,
     ⟨⟨5243548852, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r96120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56694271762 104485552128 :=
  path (face J) hinv route10r96120 (by decide +kernel)

/-- Row (2,10), `t = 96140 + 177147z`: buyer `56706068242 + 104485552128z`. -/
def route10r96140 : Chain :=
  ⟨⟨56706068242, 104485552128⟩, 16,
    [⟨⟨26913231604, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨10489279771, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨22402397323, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨41957119090, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12601348498, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r96140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56706068242 104485552128 :=
  path (face J) hinv route10r96140 (by decide +kernel)

/-- Row (2,10), `t = 96545 + 177147z`: buyer `56944946962 + 104485552128z`. -/
def route10r96545 : Chain :=
  ⟨⟨56944946962, 104485552128⟩, 16,
    [⟨⟨42133866715, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨156227563, 286654464⟩, false, 17, 17⟩,
     ⟨⟨12654432658, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r96545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56944946962 104485552128 :=
  path (face J) hinv route10r96545 (by decide +kernel)

/-- Row (2,10), `t = 96595 + 177147z`: buyer `56974438162 + 104485552128z`. -/
def route10r96595 : Chain :=
  ⟨⟨56974438162, 104485552128⟩, 16,
    [⟨⟨26676645940, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5269460923, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2964071755, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨21077843707, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r96595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56974438162 104485552128 :=
  path (face J) hinv route10r96595 (by decide +kernel)

/-- Row (2,10), `t = 96608 + 177147z`: buyer `56982105874 + 104485552128z`. -/
def route10r96608 : Chain :=
  ⟨⟨56982105874, 104485552128⟩, 16,
    [⟨⟨48078651826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨42161360788, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨351741394, 644972544⟩, false, 15, 15⟩,
     ⟨⟨8893412011, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12662690194, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r96608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56982105874 104485552128 :=
  path (face J) hinv route10r96608 (by decide +kernel)

/-- Row (2,10), `t = 96799 + 177147z`: buyer `57094762258 + 104485552128z`. -/
def route10r96799 : Chain :=
  ⟨⟨57094762258, 104485552128⟩, 16,
    [⟨⟨48173705650, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15037303636, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2970331570, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨10561178971, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨30074607307, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨22555955467, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨10561178962, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r96799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57094762258 104485552128 :=
  path (face J) hinv route10r96799 (by decide +kernel)

/-- Row (2,10), `t = 96864 + 177147z`: buyer `57133100818 + 104485552128z`. -/
def route10r96864 : Chain :=
  ⟨⟨57133100818, 104485552128⟩, 16,
    [⟨⟨45142203115, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨42273082738, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨176336731, 322486272⟩, true, 14, 14⟩,
     ⟨⟨10031600692, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r96864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57133100818 104485552128 :=
  path (face J) hinv route10r96864 (by decide +kernel)

/-- Row (2,10), `t = 97002 + 177147z`: buyer `57214496530 + 104485552128z`. -/
def route10r97002 : Chain :=
  ⟨⟨57214496530, 104485552128⟩, 16,
    [⟨⟨48274731442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22603257883, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨23812485652, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨42333307867, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r97002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57214496530 104485552128 :=
  path (face J) hinv route10r97002 (by decide +kernel)

/-- Row (2,10), `t = 97018 + 177147z`: buyer `57223933714 + 104485552128z`. -/
def route10r97018 : Chain :=
  ⟨⟨57223933714, 104485552128⟩, 16,
    [⟨⟨48282694066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23816413396, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨42340290580, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨33910479307, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨26793465076, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r97018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57223933714 104485552128 :=
  path (face J) hinv route10r97018 (by decide +kernel)

/-- Row (2,10), `t = 97094 + 177147z`: buyer `57268760338 + 104485552128z`. -/
def route10r97094 : Chain :=
  ⟨⟨57268760338, 104485552128⟩, 16,
    [⟨⟨48320516530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨42373457938, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1590798898, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨22624695442, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨12726391186, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r97094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57268760338 104485552128 :=
  path (face J) hinv route10r97094 (by decide +kernel)

/-- Row (2,10), `t = 97143 + 177147z`: buyer `57297661714 + 104485552128z`. -/
def route10r97143 : Chain :=
  ⟨⟨57297661714, 104485552128⟩, 16,
    [⟨⟨33954169906, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨23847098635, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8488542484, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨42394842226, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r97143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57297661714 104485552128 :=
  path (face J) hinv route10r97143 (by decide +kernel)

/-- Row (2,10), `t = 97252 + 177147z`: buyer `57361952530 + 104485552128z`. -/
def route10r97252 : Chain :=
  ⟨⟨57361952530, 104485552128⟩, 16,
    [⟨⟨48399147442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11936928187, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨265564594, 483729408⟩, true, 13, 13⟩,
     ⟨⟨31831808500, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨42442411339, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r97252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57361952530 104485552128 :=
  path (face J) hinv route10r97252 (by decide +kernel)

/-- Row (2,10), `t = 97319 + 177147z`: buyer `57401470738 + 104485552128z`. -/
def route10r97319 : Chain :=
  ⟨⟨57401470738, 104485552128⟩, 16,
    [⟨⟨27243276148, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨53753183380, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨5308956379, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨42471651259, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨12755882386, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r97319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57401470738 104485552128 :=
  path (face J) hinv route10r97319 (by decide +kernel)

/-- Row (2,10), `t = 97414 + 177147z`: buyer `57457504018 + 104485552128z`. -/
def route10r97414 : Chain :=
  ⟨⟨57457504018, 104485552128⟩, 16,
    [⟨⟨27269870068, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15132840562, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3783210130, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨11956812283, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨21256555195, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r97414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57457504018 104485552128 :=
  path (face J) hinv route10r97414 (by decide +kernel)

/-- Row (2,10), `t = 97674 + 177147z`: buyer `57610858258 + 104485552128z`. -/
def route10r97674 : Chain :=
  ⟨⟨57610858258, 104485552128⟩, 16,
    [⟨⟨45519690475, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨3371828923, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨749295316, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨10656644500, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r97674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57610858258 104485552128 :=
  path (face J) hinv route10r97674 (by decide +kernel)

/-- Row (2,10), `t = 97913 + 177147z`: buyer `57751826194 + 104485552128z`. -/
def route10r97913 : Chain :=
  ⟨⟨57751826194, 104485552128⟩, 16,
    [⟨⟨42730880923, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12833739154, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r97913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57751826194 104485552128 :=
  path (face J) hinv route10r97913 (by decide +kernel)

/-- Row (2,10), `t = 98111 + 177147z`: buyer `57868611346 + 104485552128z`. -/
def route10r98111 : Chain :=
  ⟨⟨57868611346, 104485552128⟩, 16,
    [⟨⟨42817290868, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨40642975675, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨34292510740, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨9031772107, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12859691410, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r98111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57868611346 104485552128 :=
  path (face J) hinv route10r98111 (by decide +kernel)

/-- Row (2,10), `t = 98160 + 177147z`: buyer `57897512722 + 104485552128z`. -/
def route10r98160 : Chain :=
  ⟨⟨57897512722, 104485552128⟩, 16,
    [⟨⟨48851026354, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27108849115, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨48193509547, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨42838675147, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r98160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57897512722 104485552128 :=
  path (face J) hinv route10r98160 (by decide +kernel)

/-- Row (2,10), `t = 98233 + 177147z`: buyer `57940569874 + 104485552128z`. -/
def route10r98233 : Chain :=
  ⟨⟨57940569874, 104485552128⟩, 16,
    [⟨⟨27129009394, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨36172012690, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨20346757138, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨21435266683, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r98233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 57940569874 104485552128 :=
  path (face J) hinv route10r98233 (by decide +kernel)

/-- Row (2,10), `t = 98344 + 177147z`: buyer `58006040338 + 104485552128z`. -/
def route10r98344 : Chain :=
  ⟨⟨58006040338, 104485552128⟩, 16,
    [⟨⟨48283847218, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16784155, 30233088⟩, true, 9, 9⟩,
     ⟨⟨42918975307, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r98344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58006040338 104485552128 :=
  path (face J) hinv route10r98344 (by decide +kernel)

/-- Row (2,10), `t = 98381 + 177147z`: buyer `58027863826 + 104485552128z`. -/
def route10r98381 : Chain :=
  ⟨⟨58027863826, 104485552128⟩, 16,
    [⟨⟨48961010098, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨42935122612, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1509437899, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨16100670898, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨12895080850, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r98381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58027863826 104485552128 :=
  path (face J) hinv route10r98381 (by decide +kernel)

/-- Row (2,10), `t = 98410 + 177147z`: buyer `58044968722 + 104485552128z`. -/
def route10r98410 : Chain :=
  ⟨⟨58044968722, 104485552128⟩, 16,
    [⟨⟨27548686324, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨42947778619, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24158125387, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5368472308, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨54355782322, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r98410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58044968722 104485552128 :=
  path (face J) hinv route10r98410 (by decide +kernel)

/-- Row (2,10), `t = 98413 + 177147z`: buyer `58046738194 + 104485552128z`. -/
def route10r98413 : Chain :=
  ⟨⟨58046738194, 104485552128⟩, 16,
    [⟨⟨48976935346, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10737271963, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨27178719634, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15288029812, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r98413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58046738194 104485552128 :=
  path (face J) hinv route10r98413 (by decide +kernel)

/-- Row (2,10), `t = 98660 + 177147z`: buyer `58192424722 + 104485552128z`. -/
def route10r98660 : Chain :=
  ⟨⟨58192424722, 104485552128⟩, 16,
    [⟨⟨27618670324, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨43056882091, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1616456242, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨5108799988, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨36329244427, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨12931649938, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r98660_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58192424722 104485552128 :=
  path (face J) hinv route10r98660 (by decide +kernel)

/-- Row (2,10), `t = 98702 + 177147z`: buyer `58217197330 + 104485552128z`. -/
def route10r98702 : Chain :=
  ⟨⟨58217197330, 104485552128⟩, 16,
    [⟨⟨5384401435, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨48459612916, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r98702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58217197330 104485552128 :=
  path (face J) hinv route10r98702 (by decide +kernel)

/-- Row (2,10), `t = 98813 + 177147z`: buyer `58282667794 + 104485552128z`. -/
def route10r98813 : Chain :=
  ⟨⟨58282667794, 104485552128⟩, 16,
    [⟨⟨27661500532, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨21561826708, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨106598386, 191102976⟩, false, 18, 18⟩,
     ⟨⟨12951703954, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r98813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58282667794 104485552128 :=
  path (face J) hinv route10r98813 (by decide +kernel)

/-- Row (2,10), `t = 98890 + 177147z`: buyer `58328084242 + 104485552128z`. -/
def route10r98890 : Chain :=
  ⟨⟨58328084242, 104485552128⟩, 16,
    [⟨⟨54620903764, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨16183971604, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2275870996, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨43157257291, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r98890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58328084242 104485552128 :=
  path (face J) hinv route10r98890 (by decide +kernel)

/-- Row (2,10), `t = 98907 + 177147z`: buyer `58338111250 + 104485552128z`. -/
def route10r98907 : Chain :=
  ⟨⟨58338111250, 104485552128⟩, 16,
    [⟨⟨49222781362, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨43164676315, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2276262226, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨10243180018, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨48560260852, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨10243180027, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r98907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58338111250 104485552128 :=
  path (face J) hinv route10r98907 (by decide +kernel)

/-- Row (2,10), `t = 98913 + 177147z`: buyer `58341650194 + 104485552128z`. -/
def route10r98913 : Chain :=
  ⟨⟨58341650194, 104485552128⟩, 16,
    [⟨⟨49225767346, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17286414868, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨12140801650, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨683691211, 1224440064⟩, false, 8, 8⟩,
     ⟨⟨8643207412, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨43167294811, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r98913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58341650194 104485552128 :=
  path (face J) hinv route10r98913 (by decide +kernel)

/-- Row (2,10), `t = 99200 + 177147z`: buyer `58510929682 + 104485552128z`. -/
def route10r99200 : Chain :=
  ⟨⟨58510929682, 104485552128⟩, 16,
    [⟨⟨49368596914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨43292545588, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨190250443, 339738624⟩, false, 22, 22⟩,
     ⟨⟨4058676082, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨13002428818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r99200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58510929682 104485552128 :=
  path (face J) hinv route10r99200 (by decide +kernel)

/-- Row (2,10), `t = 99341 + 177147z`: buyer `58594094866 + 104485552128z`. -/
def route10r99341 : Chain :=
  ⟨⟨58594094866, 104485552128⟩, 16,
    [⟨⟨49438767538, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨43354079947, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1714687732, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨43354079956, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r99341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58594094866 104485552128 :=
  path (face J) hinv route10r99341 (by decide +kernel)

/-- Row (2,10), `t = 99416 + 177147z`: buyer `58638331666 + 104485552128z`. -/
def route10r99416 : Chain :=
  ⟨⟨58638331666, 104485552128⟩, 16,
    [⟨⟨43386810994, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13030740370, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r99416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58638331666 104485552128 :=
  path (face J) hinv route10r99416 (by decide +kernel)

/-- Row (2,10), `t = 99632 + 177147z`: buyer `58765733650 + 104485552128z`. -/
def route10r99632 : Chain :=
  ⟨⟨58765733650, 104485552128⟩, 16,
    [⟨⟨27890768116, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨21740538196, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨95539474, 169869312⟩, false, 21, 21⟩,
     ⟨⟨13059051922, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r99632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58765733650 104485552128 :=
  path (face J) hinv route10r99632 (by decide +kernel)

/-- Row (2,10), `t = 99775 + 177147z`: buyer `58850078482 + 104485552128z`. -/
def route10r99775 : Chain :=
  ⟨⟨58850078482, 104485552128⟩, 16,
    [⟨⟨43543483579, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨43543483570, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15499609147, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r99775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58850078482 104485552128 :=
  path (face J) hinv route10r99775 (by decide +kernel)

/-- Row (2,10), `t = 99785 + 177147z`: buyer `58855976722 + 104485552128z`. -/
def route10r99785 : Chain :=
  ⟨⟨58855976722, 104485552128⟩, 16,
    [⟨⟨49659730354, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21773923858, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13079105938, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r99785_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58855976722 104485552128 :=
  path (face J) hinv route10r99785 (by decide +kernel)

/-- Row (2,10), `t = 99908 + 177147z`: buyer `58928525074 + 104485552128z`. -/
def route10r99908 : Chain :=
  ⟨⟨58928525074, 104485552128⟩, 16,
    [⟨⟨52380911179, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨57547387, 102036672⟩, false, 6, 6⟩,
     ⟨⟨2299299220, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨21800763316, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r99908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58928525074 104485552128 :=
  path (face J) hinv route10r99908 (by decide +kernel)

/-- Row (2,10), `t = 99919 + 177147z`: buyer `58935013138 + 104485552128z`. -/
def route10r99919 : Chain :=
  ⟨⟨58935013138, 104485552128⟩, 16,
    [⟨⟨43606327186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11641484116, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3066069835, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨20695971691, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r99919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58935013138 104485552128 :=
  path (face J) hinv route10r99919 (by decide +kernel)

/-- Row (2,10), `t = 99960 + 177147z`: buyer `58959195922 + 104485552128z`. -/
def route10r99960 : Chain :=
  ⟨⟨58959195922, 104485552128⟩, 16,
    [⟨⟨49746821554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7764173947, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨21812110075, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r99960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 58959195922 104485552128 :=
  path (face J) hinv route10r99960 (by decide +kernel)

/-- Row (2,10), `t = 100089 + 177147z`: buyer `59035283218 + 104485552128z`. -/
def route10r100089 : Chain :=
  ⟨⟨59035283218, 104485552128⟩, 16,
    [⟨⟨49811020210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24570291115, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13820788756, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨511881067, 905969664⟩, true, 25, 25⟩,
     ⟨⟨21840258772, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r100089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59035283218 104485552128 :=
  path (face J) hinv route10r100089 (by decide +kernel)

/-- Row (2,10), `t = 100114 + 177147z`: buyer `59050028818 + 104485552128z`. -/
def route10r100114 : Chain :=
  ⟨⟨59050028818, 104485552128⟩, 16,
    [⟨⟨49823461810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨43691427883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23328406450, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨15552270964, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r100114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59050028818 104485552128 :=
  path (face J) hinv route10r100114 (by decide +kernel)

/-- Row (2,10), `t = 100160 + 177147z`: buyer `59077160722 + 104485552128z`. -/
def route10r100160 : Chain :=
  ⟨⟨59077160722, 104485552128⟩, 16,
    [⟨⟨49846354354, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨43711502923, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨576274699, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨43711502932, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r100160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59077160722 104485552128 :=
  path (face J) hinv route10r100160 (by decide +kernel)

/-- Row (2,10), `t = 100235 + 177147z`: buyer `59121397522 + 104485552128z`. -/
def route10r100235 : Chain :=
  ⟨⟨59121397522, 104485552128⟩, 16,
    [⟨⟨43744233970, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨324397243, 573308928⟩, true, 18, 18⟩,
     ⟨⟨21872117179, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13840948756, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13138088338, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r100235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59121397522 104485552128 :=
  path (face J) hinv route10r100235 (by decide +kernel)

/-- Row (2,10), `t = 100281 + 177147z`: buyer `59148529426 + 104485552128z`. -/
def route10r100281 : Chain :=
  ⟨⟨59148529426, 104485552128⟩, 16,
    [⟨⟨43764309010, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20770951348, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r100281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59148529426 104485552128 :=
  path (face J) hinv route10r100281 (by decide +kernel)

/-- Row (2,10), `t = 100330 + 177147z`: buyer `59177430802 + 104485552128z`. -/
def route10r100330 : Chain :=
  ⟨⟨59177430802, 104485552128⟩, 16,
    [⟨⟨49930957234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨36944178706, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨10946423323, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r100330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59177430802 104485552128 :=
  path (face J) hinv route10r100330 (by decide +kernel)

/-- Row (2,10), `t = 100377 + 177147z`: buyer `59205152530 + 104485552128z`. -/
def route10r100377 : Chain :=
  ⟨⟨59205152530, 104485552128⟩, 16,
    [⟨⟨49954347442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2737887796, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨21903103819, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨49281980338, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r100377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59205152530 104485552128 :=
  path (face J) hinv route10r100377 (by decide +kernel)

/-- Row (2,10), `t = 100404 + 177147z`: buyer `59221077778 + 104485552128z`. -/
def route10r100404 : Chain :=
  ⟨⟨59221077778, 104485552128⟩, 16,
    [⟨⟨49967784370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨49295236402, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20796427954, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨974832562, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨10954496980, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r100404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59221077778 104485552128 :=
  path (face J) hinv route10r100404 (by decide +kernel)

/-- Row (2,10), `t = 100604 + 177147z`: buyer `59339042578 + 104485552128z`. -/
def route10r100604 : Chain :=
  ⟨⟨59339042578, 104485552128⟩, 16,
    [⟨⟨50067317170, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21952635346, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13186453906, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r100604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59339042578 104485552128 :=
  path (face J) hinv route10r100604 (by decide +kernel)

/-- Row (2,10), `t = 100880 + 177147z`: buyer `59501834002 + 104485552128z`. -/
def route10r100880 : Chain :=
  ⟨⟨59501834002, 104485552128⟩, 16,
    [⟨⟨52890519115, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨55720053298, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨6965006635, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨22012860475, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨22012860466, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r100880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59501834002 104485552128 :=
  path (face J) hinv route10r100880 (by decide +kernel)

/-- Row (2,10), `t = 101054 + 177147z`: buyer `59604463378 + 104485552128z`. -/
def route10r101054 : Chain :=
  ⟨⟨59604463378, 104485552128⟩, 16,
    [⟨⟨44101656946, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3488509972, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨193806100, 339738624⟩, true, 22, 22⟩,
     ⟨⟨4134530260, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨13245436306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r101054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59604463378 104485552128 :=
  path (face J) hinv route10r101054 (by decide +kernel)

/-- Row (2,10), `t = 101086 + 177147z`: buyer `59623337746 + 104485552128z`. -/
def route10r101086 : Chain :=
  ⟨⟨59623337746, 104485552128⟩, 16,
    [⟨⟨50307191218, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22057811092, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5888724724, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨23554898866, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨15703265908, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r101086_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59623337746 104485552128 :=
  path (face J) hinv route10r101086 (by decide +kernel)

/-- Row (2,10), `t = 101238 + 177147z`: buyer `59712990994 + 104485552128z`. -/
def route10r101238 : Chain :=
  ⟨⟨59712990994, 104485552128⟩, 16,
    [⟨⟨44181957106, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10484585524, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r101238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59712990994 104485552128 :=
  path (face J) hinv route10r101238 (by decide +kernel)

/-- Row (2,10), `t = 101414 + 177147z`: buyer `59816800018 + 104485552128z`. -/
def route10r101414 : Chain :=
  ⟨⟨59816800018, 104485552128⟩, 16,
    [⟨⟨50470425010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22129382971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13292622226, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r101414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59816800018 104485552128 :=
  path (face J) hinv route10r101414 (by decide +kernel)

/-- Row (2,10), `t = 101448 + 177147z`: buyer `59836854034 + 104485552128z`. -/
def route10r101448 : Chain :=
  ⟨⟨59836854034, 104485552128⟩, 16,
    [⟨⟨24903902260, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨14008445236, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨2954906452, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨22136802004, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨42025335067, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r101448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59836854034 104485552128 :=
  path (face J) hinv route10r101448 (by decide +kernel)

/-- Row (2,10), `t = 101496 + 177147z`: buyer `59865165586 + 104485552128z`. -/
def route10r101496 : Chain :=
  ⟨⟨59865165586, 104485552128⟩, 16,
    [⟨⟨50511233458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨49831370866, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3941739307, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨33220914004, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨11073637972, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r101496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59865165586 104485552128 :=
  path (face J) hinv route10r101496 (by decide +kernel)

/-- Row (2,10), `t = 101699 + 177147z`: buyer `59984899858 + 104485552128z`. -/
def route10r101699 : Chain :=
  ⟨⟨59984899858, 104485552128⟩, 16,
    [⟨⟨53319910987, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5547892852, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨23142322, 40310784⟩, true, 11, 11⟩,
     ⟨⟨5266164052, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨22191571954, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r101699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 59984899858 104485552128 :=
  path (face J) hinv route10r101699 (by decide +kernel)

/-- Row (2,10), `t = 101752 + 177147z`: buyer `60016160530 + 104485552128z`. -/
def route10r101752 : Chain :=
  ⟨⟨60016160530, 104485552128⟩, 16,
    [⟨⟨50638635442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨44406273835, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1040772043, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨44406273844, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r101752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60016160530 104485552128 :=
  path (face J) hinv route10r101752 (by decide +kernel)

/-- Row (2,10), `t = 101979 + 177147z`: buyer `60150050578 + 104485552128z`. -/
def route10r101979 : Chain :=
  ⟨⟨60150050578, 104485552128⟩, 16,
    [⟨⟨50751605170, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨44505339787, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18775690228, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨7040883835, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r101979_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60150050578 104485552128 :=
  path (face J) hinv route10r101979 (by decide +kernel)

/-- Row (2,10), `t = 102058 + 177147z`: buyer `60196646674 + 104485552128z`. -/
def route10r102058 : Chain :=
  ⟨⟨60196646674, 104485552128⟩, 16,
    [⟨⟨50790920626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22269908242, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18790235083, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨15854260852, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r102058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60196646674 104485552128 :=
  path (face J) hinv route10r102058 (by decide +kernel)

/-- Row (2,10), `t = 102315 + 177147z`: buyer `60348231442 + 104485552128z`. -/
def route10r102315 : Chain :=
  ⟨⟨60348231442, 104485552128⟩, 16,
    [⟨⟨50918820274, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17880957460, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨662257684, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨11162993716, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r102315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60348231442 104485552128 :=
  path (face J) hinv route10r102315 (by decide +kernel)

/-- Row (2,10), `t = 102393 + 177147z`: buyer `60394237714 + 104485552128z`. -/
def route10r102393 : Chain :=
  ⟨⟨60394237714, 104485552128⟩, 16,
    [⟨⟨15906301291, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨44686015147, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r102393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60394237714 104485552128 :=
  path (face J) hinv route10r102393 (by decide +kernel)

/-- Row (2,10), `t = 102451 + 177147z`: buyer `60428447506 + 104485552128z`. -/
def route10r102451 : Chain :=
  ⟨⟨60428447506, 104485552128⟩, 16,
    [⟨⟨50986502578, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22355663572, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25150121524, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r102451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60428447506 104485552128 :=
  path (face J) hinv route10r102451 (by decide +kernel)

/-- Row (2,10), `t = 102525 + 177147z`: buyer `60472094482 + 104485552128z`. -/
def route10r102525 : Chain :=
  ⟨⟨60472094482, 104485552128⟩, 16,
    [⟨⟨11945105083, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨8389429003, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨44743621780, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r102525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60472094482 104485552128 :=
  path (face J) hinv route10r102525 (by decide +kernel)

/-- Row (2,10), `t = 102530 + 177147z`: buyer `60475043602 + 104485552128z`. -/
def route10r102530 : Chain :=
  ⟨⟨60475043602, 104485552128⟩, 16,
    [⟨⟨51025818034, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨56631407986, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨44745803956, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14157851860, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨21236777803, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨13438898578, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r102530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60475043602 104485552128 :=
  path (face J) hinv route10r102530 (by decide +kernel)

/-- Row (2,10), `t = 102575 + 177147z`: buyer `60501585682 + 104485552128z`. -/
def route10r102575 : Chain :=
  ⟨⟨60501585682, 104485552128⟩, 16,
    [⟨⟨51048212914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25180561387, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1680599602, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨11191360564, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨22382721163, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13444796818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r102575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60501585682 104485552128 :=
  path (face J) hinv route10r102575 (by decide +kernel)

/-- Row (2,10), `t = 102689 + 177147z`: buyer `60568825618 + 104485552128z`. -/
def route10r102689 : Chain :=
  ⟨⟨60568825618, 104485552128⟩, 16,
    [⟨⟨53838956107, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨787767058, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨50417088724, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5317427764, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨44815193659, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r102689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60568825618 104485552128 :=
  path (face J) hinv route10r102689 (by decide +kernel)

/-- Row (2,10), `t = 102692 + 177147z`: buyer `60570595090 + 104485552128z`. -/
def route10r102692 : Chain :=
  ⟨⟨60570595090, 104485552128⟩, 16,
    [⟨⟨11204125723, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7090110811, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨13460132242, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r102692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60570595090 104485552128 :=
  path (face J) hinv route10r102692 (by decide +kernel)

/-- Row (2,10), `t = 102755 + 177147z`: buyer `60607754002 + 104485552128z`. -/
def route10r102755 : Chain :=
  ⟨⟨60607754002, 104485552128⟩, 16,
    [⟨⟨44843996971, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33632997778, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨13468389778, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r102755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60607754002 104485552128 :=
  path (face J) hinv route10r102755 (by decide +kernel)

/-- Row (2,10), `t = 102861 + 177147z`: buyer `60670275346 + 104485552128z`. -/
def route10r102861 : Chain :=
  ⟨⟨60670275346, 104485552128⟩, 16,
    [⟨⟨47937007675, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10652668372, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4208461579, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨11222564212, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r102861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60670275346 104485552128 :=
  path (face J) hinv route10r102861 (by decide +kernel)

/-- Row (2,10), `t = 103061 + 177147z`: buyer `60788240146 + 104485552128z`. -/
def route10r103061 : Chain :=
  ⟨⟨60788240146, 104485552128⟩, 16,
    [⟨⟨28850668660, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨22488769810, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13508497810, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r103061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60788240146 104485552128 :=
  path (face J) hinv route10r103061 (by decide +kernel)

/-- Row (2,10), `t = 103167 + 177147z`: buyer `60850761490 + 104485552128z`. -/
def route10r103167 : Chain :=
  ⟨⟨60850761490, 104485552128⟩, 16,
    [⟨⟨51342830002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18994415410, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4748603851, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨11255949874, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r103167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60850761490 104485552128 :=
  path (face J) hinv route10r103167 (by decide +kernel)

/-- Row (2,10), `t = 103273 + 177147z`: buyer `60913282834 + 104485552128z`. -/
def route10r103273 : Chain :=
  ⟨⟨60913282834, 104485552128⟩, 16,
    [⟨⟨22535029684, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4225318066, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨16043004532, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r103273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60913282834 104485552128 :=
  path (face J) hinv route10r103273 (by decide +kernel)

/-- Row (2,10), `t = 103281 + 177147z`: buyer `60918001426 + 104485552128z`. -/
def route10r103281 : Chain :=
  ⟨⟨60918001426, 104485552128⟩, 16,
    [⟨⟨45073550683, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10696164859, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r103281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60918001426 104485552128 :=
  path (face J) hinv route10r103281 (by decide +kernel)

/-- Row (2,10), `t = 103365 + 177147z`: buyer `60967546642 + 104485552128z`. -/
def route10r103365 : Chain :=
  ⟨⟨60967546642, 104485552128⟩, 16,
    [⟨⟨16057296235, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨59538619, 102036672⟩, false, 6, 6⟩,
     ⟨⟨4757717332, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨22555104724, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r103365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60967546642 104485552128 :=
  path (face J) hinv route10r103365 (by decide +kernel)

/-- Row (2,10), `t = 103407 + 177147z`: buyer `60992319250 + 104485552128z`. -/
def route10r103407 : Chain :=
  ⟨⟨60992319250, 104485552128⟩, 16,
    [⟨⟨50769606187, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨892434484, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨11282134708, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r103407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60992319250 104485552128 :=
  path (face J) hinv route10r103407 (by decide +kernel)

/-- Row (2,10), `t = 103518 + 177147z`: buyer `61057789714 + 104485552128z`. -/
def route10r103518 : Chain :=
  ⟨⟨61057789714, 104485552128⟩, 16,
    [⟨⟨28978599412, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨38118077524, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨19059039154, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨22588490386, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r103518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61057789714 104485552128 :=
  path (face J) hinv route10r103518 (by decide +kernel)

/-- Row (2,10), `t = 103555 + 177147z`: buyer `61079613202 + 104485552128z`. -/
def route10r103555 : Chain :=
  ⟨⟨61079613202, 104485552128⟩, 16,
    [⟨⟨51535923634, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28598776363, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨11298282004, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22596564043, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r103555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61079613202 104485552128 :=
  path (face J) hinv route10r103555 (by decide +kernel)

/-- Row (2,10), `t = 103603 + 177147z`: buyer `61107924754 + 104485552128z`. -/
def route10r103603 : Chain :=
  ⟨⟨61107924754, 104485552128⟩, 16,
    [⟨⟨51559811506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16094268244, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨167648626, 286654464⟩, false, 17, 17⟩,
     ⟨⟨9537344146, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨45214075954, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r103603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61107924754 104485552128 :=
  path (face J) hinv route10r103603 (by decide +kernel)

/-- Row (2,10), `t = 103709 + 177147z`: buyer `61170446098 + 104485552128z`. -/
def route10r103709 : Chain :=
  ⟨⟨61170446098, 104485552128⟩, 16,
    [⟨⟨45260335828, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22630168018, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14320653076, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨13593432466, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r103709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61170446098 104485552128 :=
  path (face J) hinv route10r103709 (by decide +kernel)

/-- Row (2,10), `t = 103727 + 177147z`: buyer `61181062930 + 104485552128z`. -/
def route10r103727 : Chain :=
  ⟨⟨61181062930, 104485552128⟩, 16,
    [⟨⟨22634095636, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21484708372, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨9548759188, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨4243892914, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨13595791762, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r103727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61181062930 104485552128 :=
  path (face J) hinv route10r103727 (by decide +kernel)

/-- Row (2,10), `t = 103871 + 177147z`: buyer `61265997586 + 104485552128z`. -/
def route10r103871 : Chain :=
  ⟨⟨61265997586, 104485552128⟩, 16,
    [⟨⟨51693185458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10904031307, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨22665517435, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨32271801202, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨13614666130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r103871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61265997586 104485552128 :=
  path (face J) hinv route10r103871 (by decide +kernel)

/-- Row (2,10), `t = 104042 + 177147z`: buyer `61366857490 + 104485552128z`. -/
def route10r104042 : Chain :=
  ⟨⟨61366857490, 104485552128⟩, 16,
    [⟨⟨11351415412, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1596292795, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨12770342290, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨13637079442, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r104042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61366857490 104485552128 :=
  path (face J) hinv route10r104042 (by decide +kernel)

/-- Row (2,10), `t = 104114 + 177147z`: buyer `61409324818 + 104485552128z`. -/
def route10r104114 : Chain :=
  ⟨⟨61409324818, 104485552128⟩, 16,
    [⟨⟨51814117810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨45437083444, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2129863339, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1797072139, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨13646516626, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r104114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61409324818 104485552128 :=
  path (face J) hinv route10r104114 (by decide +kernel)

/-- Row (2,10), `t = 104123 + 177147z`: buyer `61414633234 + 104485552128z`. -/
def route10r104123 : Chain :=
  ⟨⟨61414633234, 104485552128⟩, 16,
    [⟨⟨45441011179, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13647696274, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r104123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61414633234 104485552128 :=
  path (face J) hinv route10r104123 (by decide +kernel)

/-- Row (2,10), `t = 104163 + 177147z`: buyer `61438226194 + 104485552128z`. -/
def route10r104163 : Chain :=
  ⟨⟨61438226194, 104485552128⟩, 16,
    [⟨⟨36407837746, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨14383343026, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨16181261362, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨45458467732, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r104163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61438226194 104485552128 :=
  path (face J) hinv route10r104163 (by decide +kernel)

/-- Row (2,10), `t = 104281 + 177147z`: buyer `61507825426 + 104485552128z`. -/
def route10r104281 : Chain :=
  ⟨⟨61507825426, 104485552128⟩, 16,
    [⟨⟨32399183764, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨10799727922, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨45509964571, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r104281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61507825426 104485552128 :=
  path (face J) hinv route10r104281 (by decide +kernel)

/-- Row (2,10), `t = 104282 + 177147z`: buyer `61508415250 + 104485552128z`. -/
def route10r104282 : Chain :=
  ⟨⟨61508415250, 104485552128⟩, 16,
    [⟨⟨54674146891, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨22755200491, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r104282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61508415250 104485552128 :=
  path (face J) hinv route10r104282 (by decide +kernel)

/-- Row (2,10), `t = 104393 + 177147z`: buyer `61573885714 + 104485552128z`. -/
def route10r104393 : Chain :=
  ⟨⟨61573885714, 104485552128⟩, 16,
    [⟨⟨45558842923, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10811326996, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨30786942898, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨13683085714, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r104393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61573885714 104485552128 :=
  path (face J) hinv route10r104393 (by decide +kernel)

/-- Row (2,10), `t = 104554 + 177147z`: buyer `61668847378 + 104485552128z`. -/
def route10r104554 : Chain :=
  ⟨⟨61668847378, 104485552128⟩, 16,
    [⟨⟨57749336731, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨32484001906, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨45629105563, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r104554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61668847378 104485552128 :=
  path (face J) hinv route10r104554 (by decide +kernel)

/-- Row (2,10), `t = 104600 + 177147z`: buyer `61695979282 + 104485552128z`. -/
def route10r104600 : Chain :=
  ⟨⟨61695979282, 104485552128⟩, 16,
    [⟨⟨52055982514, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11412295147, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨45649180603, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13710217618, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r104600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61695979282 104485552128 :=
  path (face J) hinv route10r104600 (by decide +kernel)

/-- Row (2,10), `t = 104805 + 177147z`: buyer `61816893202 + 104485552128z`. -/
def route10r104805 : Chain :=
  ⟨⟨61816893202, 104485552128⟩, 16,
    [⟨⟨52158003634, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38591982091, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨5717330578, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11434661362, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r104805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61816893202 104485552128 :=
  path (face J) hinv route10r104805 (by decide +kernel)

/-- Row (2,10), `t = 105010 + 177147z`: buyer `61937807122 + 104485552128z`. -/
def route10r105010 : Chain :=
  ⟨⟨61937807122, 104485552128⟩, 16,
    [⟨⟨58001202091, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨10875225394, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨5728513780, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨51556624084, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r105010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61937807122 104485552128 :=
  path (face J) hinv route10r105010 (by decide +kernel)

/-- Row (2,10), `t = 105100 + 177147z`: buyer `61990891282 + 104485552128z`. -/
def route10r105100 : Chain :=
  ⟨⟨61990891282, 104485552128⟩, 16,
    [⟨⟨52304814514, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5733423442, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17200270324, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨48980457307, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r105100_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 61990891282 104485552128 :=
  path (face J) hinv route10r105100 (by decide +kernel)

/-- Row (2,10), `t = 105212 + 177147z`: buyer `62056951570 + 104485552128z`. -/
def route10r105212 : Chain :=
  ⟨⟨62056951570, 104485552128⟩, 16,
    [⟨⟨45916265899, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13790433682, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r105212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62056951570 104485552128 :=
  path (face J) hinv route10r105212 (by decide +kernel)

/-- Row (2,10), `t = 105248 + 177147z`: buyer `62078185234 + 104485552128z`. -/
def route10r105248 : Chain :=
  ⟨⟨62078185234, 104485552128⟩, 16,
    [⟨⟨22965988402, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5741497099, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨24524715250, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨38755105588, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨179421787, 301989888⟩, true, 25, 25⟩,
     ⟨⟨45931976596, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13795152274, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r105248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62078185234 104485552128 :=
  path (face J) hinv route10r105248 (by decide +kernel)

/-- Row (2,10), `t = 105255 + 177147z`: buyer `62082314002 + 104485552128z`. -/
def route10r105255 : Chain :=
  ⟨⟨62082314002, 104485552128⟩, 16,
    [⟨⟨52381952434, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8175448756, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2422355275, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨45935031700, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r105255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62082314002 104485552128 :=
  path (face J) hinv route10r105255 (by decide +kernel)

/-- Row (2,10), `t = 105365 + 177147z`: buyer `62147194642 + 104485552128z`. -/
def route10r105365 : Chain :=
  ⟨⟨62147194642, 104485552128⟩, 16,
    [⟨⟨22991518612, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17243638642, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨7274660059, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨13810487698, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r105365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62147194642 104485552128 :=
  path (face J) hinv route10r105365 (by decide +kernel)

/-- Row (2,10), `t = 105617 + 177147z`: buyer `62295830290 + 104485552128z`. -/
def route10r105617 : Chain :=
  ⟨⟨62295830290, 104485552128⟩, 16,
    [⟨⟨46093013524, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23046508018, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11523253204, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨60835771, 102036672⟩, true, 6, 6⟩,
     ⟨⟨13843517842, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r105617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62295830290 104485552128 :=
  path (face J) hinv route10r105617 (by decide +kernel)

/-- Row (2,10), `t = 105709 + 177147z`: buyer `62350094098 + 104485552128z`. -/
def route10r105709 : Chain :=
  ⟨⟨62350094098, 104485552128⟩, 16,
    [⟨⟨52607891890, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46133163595, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨43790464018, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6927788251, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨43790463892, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r105709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62350094098 104485552128 :=
  path (face J) hinv route10r105709 (by decide +kernel)

/-- Row (2,10), `t = 105779 + 177147z`: buyer `62391381778 + 104485552128z`. -/
def route10r105779 : Chain :=
  ⟨⟨62391381778, 104485552128⟩, 16,
    [⟨⟨52642728370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23081856283, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1733093938, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨6491772082, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨38950632370, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨13864751506, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r105779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62391381778 104485552128 :=
  path (face J) hinv route10r105779 (by decide +kernel)

/-- Row (2,10), `t = 105782 + 177147z`: buyer `62393151250 + 104485552128z`. -/
def route10r105782 : Chain :=
  ⟨⟨62393151250, 104485552128⟩, 16,
    [⟨⟨29612374516, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨18486859627, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨23082510907, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3651725332, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨43820704306, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r105782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62393151250 104485552128 :=
  path (face J) hinv route10r105782 (by decide +kernel)

/-- Row (2,10), `t = 105804 + 177147z`: buyer `62406127378 + 104485552128z`. -/
def route10r105804 : Chain :=
  ⟨⟨62406127378, 104485552128⟩, 16,
    [⟨⟨52655169970, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34630967188, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨25973225236, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨46174622923, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r105804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62406127378 104485552128 :=
  path (face J) hinv route10r105804 (by decide +kernel)

/-- Row (2,10), `t = 106238 + 177147z`: buyer `62662110994 + 104485552128z`. -/
def route10r106238 : Chain :=
  ⟨⟨62662110994, 104485552128⟩, 16,
    [⟨⟨46364026555, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26079764914, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨734321611, 1224440064⟩, false, 8, 8⟩,
     ⟨⟨5501200402, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨13924913554, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r106238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62662110994 104485552128 :=
  path (face J) hinv route10r106238 (by decide +kernel)

/-- Row (2,10), `t = 106301 + 177147z`: buyer `62699269906 + 104485552128z`. -/
def route10r106301 : Chain :=
  ⟨⟨62699269906, 104485552128⟩, 16,
    [⟨⟨52902508978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46391520619, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨44035701211, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨44035701067, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨13933171090, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r106301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62699269906 104485552128 :=
  path (face J) hinv route10r106301 (by decide +kernel)

/-- Row (2,10), `t = 106425 + 177147z`: buyer `62772408082 + 104485552128z`. -/
def route10r106425 : Chain :=
  ⟨⟨62772408082, 104485552128⟩, 16,
    [⟨⟨52964219314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29391378994, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨11611408987, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r106425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62772408082 104485552128 :=
  path (face J) hinv route10r106425 (by decide +kernel)

/-- Row (2,10), `t = 106436 + 177147z`: buyer `62778896146 + 104485552128z`. -/
def route10r106436 : Chain :=
  ⟨⟨62778896146, 104485552128⟩, 16,
    [⟨⟨46450436500, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4899069451, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨13950865810, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r106436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62778896146 104485552128 :=
  path (face J) hinv route10r106436 (by decide +kernel)

/-- Row (2,10), `t = 106463 + 177147z`: buyer `62794821394 + 104485552128z`. -/
def route10r106463 : Chain :=
  ⟨⟨62794821394, 104485552128⟩, 16,
    [⟨⟨52983130546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23231109835, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13954404754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r106463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62794821394 104485552128 :=
  path (face J) hinv route10r106463 (by decide +kernel)

/-- Row (2,10), `t = 106571 + 177147z`: buyer `62858522386 + 104485552128z`. -/
def route10r106571 : Chain :=
  ⟨⟨62858522386, 104485552128⟩, 16,
    [⟨⟨53036878258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46509352372, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1746070066, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨24832996498, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨13968560530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r106571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62858522386 104485552128 :=
  path (face J) hinv route10r106571 (by decide +kernel)

/-- Row (2,10), `t = 106787 + 177147z`: buyer `62985924370 + 104485552128z`. -/
def route10r106787 : Chain :=
  ⟨⟨62985924370, 104485552128⟩, 16,
    [⟨⟨53144373682, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11210141323, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨11650904443, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13996872082, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r106787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62985924370 104485552128 :=
  path (face J) hinv route10r106787 (by decide +kernel)

/-- Row (2,10), `t = 106833 + 177147z`: buyer `63013056274 + 104485552128z`. -/
def route10r106833 : Chain :=
  ⟨⟨63013056274, 104485552128⟩, 16,
    [⟨⟨44256083419, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨52451654491, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨4667633803, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨46623692818, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r106833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63013056274 104485552128 :=
  path (face J) hinv route10r106833 (by decide +kernel)

/-- Row (2,10), `t = 106963 + 177147z`: buyer `63089733394 + 104485552128z`. -/
def route10r106963 : Chain :=
  ⟨⟨63089733394, 104485552128⟩, 16,
    [⟨⟨53231962546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11077484050, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨23340213307, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨49848678235, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r106963_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63089733394 104485552128 :=
  path (face J) hinv route10r106963 (by decide +kernel)

/-- Row (2,10), `t = 106989 + 177147z`: buyer `63105068818 + 104485552128z`. -/
def route10r106989 : Chain :=
  ⟨⟨63105068818, 104485552128⟩, 16,
    [⟨⟨53244901810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39396183787, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8310132523, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨11672943346, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r106989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63105068818 104485552128 :=
  path (face J) hinv route10r106989 (by decide +kernel)

/-- Row (2,10), `t = 107057 + 177147z`: buyer `63145176850 + 104485552128z`. -/
def route10r107057 : Chain :=
  ⟨⟨63145176850, 104485552128⟩, 16,
    [⟨⟨46721449531, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1754032690, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨24946242706, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨14032261522, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r107057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63145176850 104485552128 :=
  path (face J) hinv route10r107057 (by decide +kernel)

/-- Row (2,10), `t = 107067 + 177147z`: buyer `63151075090 + 104485552128z`. -/
def route10r107067 : Chain :=
  ⟨⟨63151075090, 104485552128⟩, 16,
    [⟨⟨53283719602, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18711429652, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨26283270187, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨23362906546, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨23362906834, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r107067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63151075090 104485552128 :=
  path (face J) hinv route10r107067 (by decide +kernel)

/-- Row (2,10), `t = 107167 + 177147z`: buyer `63210057490 + 104485552128z`. -/
def route10r107167 : Chain :=
  ⟨⟨63210057490, 104485552128⟩, 16,
    [⟨⟨53333486002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11692363762, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨44394443668, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r107167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63210057490 104485552128 :=
  path (face J) hinv route10r107167 (by decide +kernel)

/-- Row (2,10), `t = 107262 + 177147z`: buyer `63266090770 + 104485552128z`. -/
def route10r107262 : Chain :=
  ⟨⟨63266090770, 104485552128⟩, 16,
    [⟨⟨35108185780, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨11702728594, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r107262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63266090770 104485552128 :=
  path (face J) hinv route10r107262 (by decide +kernel)

/-- Row (2,10), `t = 107390 + 177147z`: buyer `63341588242 + 104485552128z`. -/
def route10r107390 : Chain :=
  ⟨⟨63341588242, 104485552128⟩, 16,
    [⟨⟨53444465074, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46866775348, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨732293362, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨14075908498, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r107390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63341588242 104485552128 :=
  path (face J) hinv route10r107390 (by decide +kernel)

/-- Row (2,10), `t = 107525 + 177147z`: buyer `63421214482 + 104485552128z`. -/
def route10r107525 : Chain :=
  ⟨⟨63421214482, 104485552128⟩, 16,
    [⟨⟨53511649714, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46925691220, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11731422898, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨309324619, 509607936⟩, false, 21, 21⟩,
     ⟨⟨14093603218, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r107525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63421214482 104485552128 :=
  path (face J) hinv route10r107525 (by decide +kernel)

/-- Row (2,10), `t = 107551 + 177147z`: buyer `63436549906 + 104485552128z`. -/
def route10r107551 : Chain :=
  ⟨⟨63436549906, 104485552128⟩, 16,
    [⟨⟨26402083867, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨46937037979, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨17601389227, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2784594763, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨16707568699, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r107551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63436549906 104485552128 :=
  path (face J) hinv route10r107551 (by decide +kernel)

/-- Row (2,10), `t = 107574 + 177147z`: buyer `63450115858 + 104485552128z`. -/
def route10r107574 : Chain :=
  ⟨⟨63450115858, 104485552128⟩, 16,
    [⟨⟨53536035250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46947075499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26407729963, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨44563044331, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r107574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63450115858 104485552128 :=
  path (face J) hinv route10r107574 (by decide +kernel)

/-- Row (2,10), `t = 107644 + 177147z`: buyer `63491403538 + 104485552128z`. -/
def route10r107644 : Chain :=
  ⟨⟨63491403538, 104485552128⟩, 16,
    [⟨⟨53570871730, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23488812235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12247570, 20155392⟩, false, 10, 10⟩,
     ⟨⟨5574005236, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨59456055988, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r107644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63491403538 104485552128 :=
  path (face J) hinv route10r107644 (by decide +kernel)

/-- Row (2,10), `t = 107696 + 177147z`: buyer `63522074386 + 104485552128z`. -/
def route10r107696 : Chain :=
  ⟨⟨63522074386, 104485552128⟩, 16,
    [⟨⟨23500159003, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14116016530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r107696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63522074386 104485552128 :=
  path (face J) hinv route10r107696 (by decide +kernel)

/-- Row (2,10), `t = 107804 + 177147z`: buyer `63585775378 + 104485552128z`. -/
def route10r107804 : Chain :=
  ⟨⟨63585775378, 104485552128⟩, 16,
    [⟨⟨30178405108, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨47047450699, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35285587732, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨275668651, 452984832⟩, false, 24, 24⟩,
     ⟨⟨14130172306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r107804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63585775378 104485552128 :=
  path (face J) hinv route10r107804 (by decide +kernel)

/-- Row (2,10), `t = 108042 + 177147z`: buyer `63726153490 + 104485552128z`. -/
def route10r108042 : Chain :=
  ⟨⟨63726153490, 104485552128⟩, 16,
    [⟨⟨53768942002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11787829300, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1473478642, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨19891961947, 32614907904⟩, true, 27, 27⟩], 16⟩

theorem row10r108042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63726153490 104485552128 :=
  path (face J) hinv route10r108042 (by decide +kernel)

/-- Row (2,10), `t = 108101 + 177147z`: buyer `63760953106 + 104485552128z`. -/
def route10r108101 : Chain :=
  ⟨⟨63760953106, 104485552128⟩, 16,
    [⟨⟨53798304178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23588532811, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11794266379, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14169100690, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r108101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63760953106 104485552128 :=
  path (face J) hinv route10r108101 (by decide +kernel)

/-- Row (2,10), `t = 108261 + 177147z`: buyer `63855324946 + 104485552128z`. -/
def route10r108261 : Chain :=
  ⟨⟨63855324946, 104485552128⟩, 16,
    [⟨⟨53877930418, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨35435168884, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨47246891851, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r108261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63855324946 104485552128 :=
  path (face J) hinv route10r108261 (by decide +kernel)

/-- Row (2,10), `t = 108423 + 177147z`: buyer `63950876434 + 104485552128z`. -/
def route10r108423 : Chain :=
  ⟨⟨63950876434, 104485552128⟩, 16,
    [⟨⟨53958551986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19962108658, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨17744096395, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨13308072436, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨23658795451, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r108423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 63950876434 104485552128 :=
  path (face J) hinv route10r108423 (by decide +kernel)

/-- Row (2,10), `t = 108528 + 177147z`: buyer `64012807954 + 104485552128z`. -/
def route10r108528 : Chain :=
  ⟨⟨64012807954, 104485552128⟩, 16,
    [⟨⟨50578021099, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨47363414356, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨370026676, 603979776⟩, false, 26, 26⟩,
     ⟨⟨11239560244, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r108528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64012807954 104485552128 :=
  path (face J) hinv route10r108528 (by decide +kernel)

/-- Row (2,10), `t = 108609 + 177147z`: buyer `64060583698 + 104485552128z`. -/
def route10r108609 : Chain :=
  ⟨⟨64060583698, 104485552128⟩, 16,
    [⟨⟨50615769835, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨3749316283, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨197717851, 322486272⟩, true, 14, 14⟩,
     ⟨⟨2499544180, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨11849690971, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r108609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64060583698 104485552128 :=
  path (face J) hinv route10r108609 (by decide +kernel)

/-- Row (2,10), `t = 108650 + 177147z`: buyer `64084766482 + 104485552128z`. -/
def route10r108650 : Chain :=
  ⟨⟨64084766482, 104485552128⟩, 16,
    [⟨⟨23708328427, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨14241059218, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r108650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64084766482 104485552128 :=
  path (face J) hinv route10r108650 (by decide +kernel)

/-- Row (2,10), `t = 108758 + 177147z`: buyer `64148467474 + 104485552128z`. -/
def route10r108758 : Chain :=
  ⟨⟨64148467474, 104485552128⟩, 16,
    [⟨⟨54125269426, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨47463789547, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25342604434, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨14255214994, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r108758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64148467474 104485552128 :=
  path (face J) hinv route10r108758 (by decide +kernel)

/-- Row (2,10), `t = 108900 + 177147z`: buyer `64232222482 + 104485552128z`. -/
def route10r108900 : Chain :=
  ⟨⟨64232222482, 104485552128⟩, 16,
    [⟨⟨54195937714, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8458564276, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨11278085707, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨11881440082, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r108900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64232222482 104485552128 :=
  path (face J) hinv route10r108900 (by decide +kernel)

/-- Row (2,10), `t = 108969 + 177147z`: buyer `64272920338 + 104485552128z`. -/
def route10r108969 : Chain :=
  ⟨⟨64272920338, 104485552128⟩, 16,
    [⟨⟨38087656498, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨13375089172, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨9521914132, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨23777936443, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r108969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64272920338 104485552128 :=
  path (face J) hinv route10r108969 (by decide +kernel)

/-- Row (2,10), `t = 109031 + 177147z`: buyer `64309489426 + 104485552128z`. -/
def route10r109031 : Chain :=
  ⟨⟨64309489426, 104485552128⟩, 16,
    [⟨⟨54261131698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33874957387, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨47582930548, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r109031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64309489426 104485552128 :=
  path (face J) hinv route10r109031 (by decide +kernel)

/-- Row (2,10), `t = 109080 + 177147z`: buyer `64338390802 + 104485552128z`. -/
def route10r109080 : Chain :=
  ⟨⟨64338390802, 104485552128⟩, 16,
    [⟨⟨30535603444, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨45186908212, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨35703236107, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨47604314827, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r109080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64338390802 104485552128 :=
  path (face J) hinv route10r109080 (by decide +kernel)

/-- Row (2,10), `t = 109134 + 177147z`: buyer `64370241298 + 104485552128z`. -/
def route10r109134 : Chain :=
  ⟨⟨64370241298, 104485552128⟩, 16,
    [⟨⟨54312391090, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11906970292, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1488371275, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨40186024507, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨17860455442, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r109134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64370241298 104485552128 :=
  path (face J) hinv route10r109134 (by decide +kernel)

/-- Row (2,10), `t = 109156 + 177147z`: buyer `64383217426 + 104485552128z`. -/
def route10r109156 : Chain :=
  ⟨⟨64383217426, 104485552128⟩, 16,
    [⟨⟨54323339698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23818741138, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨33118939, 53747712⟩, true, 13, 13⟩,
     ⟨⟨11304597844, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨11304597835, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨30145594258, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r109156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64383217426 104485552128 :=
  path (face J) hinv route10r109156 (by decide +kernel)

/-- Row (2,10), `t = 109258 + 177147z`: buyer `64443379474 + 104485552128z`. -/
def route10r109258 : Chain :=
  ⟨⟨64443379474, 104485552128⟩, 16,
    [⟨⟨54374101426, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨47681996491, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6705280756, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨47681996500, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r109258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64443379474 104485552128 :=
  path (face J) hinv route10r109258 (by decide +kernel)

/-- Row (2,10), `t = 109279 + 177147z`: buyer `64455765778 + 104485552128z`. -/
def route10r109279 : Chain :=
  ⟨⟨64455765778, 104485552128⟩, 16,
    [⟨⟨54384552370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22634672203, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨223804747, 362797056⟩, false, 11, 11⟩,
     ⟨⟨2235523186, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨23845580596, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r109279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64455765778 104485552128 :=
  path (face J) hinv route10r109279 (by decide +kernel)

/-- Row (2,10), `t = 109304 + 177147z`: buyer `64470511378 + 104485552128z`. -/
def route10r109304 : Chain :=
  ⟨⟨64470511378, 104485552128⟩, 16,
    [⟨⟨57307121227, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨40248623026, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨47702071540, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r109304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64470511378 104485552128 :=
  path (face J) hinv route10r109304 (by decide +kernel)

/-- Row (2,10), `t = 109399 + 177147z`: buyer `64526544658 + 104485552128z`. -/
def route10r109399 : Chain :=
  ⟨⟨64526544658, 104485552128⟩, 16,
    [⟨⟨54444272050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13427868052, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2983970674, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨47743530859, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r109399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64526544658 104485552128 :=
  path (face J) hinv route10r109399 (by decide +kernel)

/-- Row (2,10), `t = 109613 + 177147z`: buyer `64652766994 + 104485552128z`. -/
def route10r109613 : Chain :=
  ⟨⟨64652766994, 104485552128⟩, 16,
    [⟨⟨23918461714, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1418990770, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨60543606484, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨14367281554, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r109613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64652766994 104485552128 :=
  path (face J) hinv route10r109613 (by decide +kernel)

/-- Row (2,10), `t = 109758 + 177147z`: buyer `64738291474 + 104485552128z`. -/
def route10r109758 : Chain :=
  ⟨⟨64738291474, 104485552128⟩, 16,
    [⟨⟨54622933426, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨47900203435, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26943864436, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨22733885620, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r109758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64738291474 104485552128 :=
  path (face J) hinv route10r109758 (by decide +kernel)

/-- Row (2,10), `t = 109790 + 177147z`: buyer `64757165842 + 104485552128z`. -/
def route10r109790 : Chain :=
  ⟨⟨64757165842, 104485552128⟩, 16,
    [⟨⟨30320684875, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2526723739, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨47914168690, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r109790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64757165842 104485552128 :=
  path (face J) hinv route10r109790 (by decide +kernel)

/-- Row (2,10), `t = 109831 + 177147z`: buyer `64781348626 + 104485552128z`. -/
def route10r109831 : Chain :=
  ⟨⟨64781348626, 104485552128⟩, 16,
    [⟨⟨30745835380, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨60664015531, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨23966030827, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11983015387, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨60664015540, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r109831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64781348626 104485552128 :=
  path (face J) hinv route10r109831 (by decide +kernel)

/-- Row (2,10), `t = 109847 + 177147z`: buyer `64790785810 + 104485552128z`. -/
def route10r109847 : Chain :=
  ⟨⟨64790785810, 104485552128⟩, 16,
    [⟨⟨54667225522, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11531367883, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨47939044276, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨53931425266, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20224283860, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨14397952402, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r109847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64790785810 104485552128 :=
  path (face J) hinv route10r109847 (by decide +kernel)

/-- Row (2,10), `t = 109899 + 177147z`: buyer `64821456658 + 104485552128z`. -/
def route10r109899 : Chain :=
  ⟨⟨64821456658, 104485552128⟩, 16,
    [⟨⟨54693104050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20233858132, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨30350788660, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨47961737803, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r109899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64821456658 104485552128 :=
  path (face J) hinv route10r109899 (by decide +kernel)

/-- Row (2,10), `t = 109971 + 177147z`: buyer `64863923986 + 104485552128z`. -/
def route10r109971 : Chain :=
  ⟨⟨64863923986, 104485552128⟩, 16,
    [⟨⟨34167005227, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨11998289899, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r109971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64863923986 104485552128 :=
  path (face J) hinv route10r109971 (by decide +kernel)

/-- Row (2,10), `t = 110061 + 177147z`: buyer `64917008146 + 104485552128z`. -/
def route10r110061 : Chain :=
  ⟨⟨64917008146, 104485552128⟩, 16,
    [⟨⟨54773725618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨40527368587, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨24016218418, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24016218427, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r110061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64917008146 104485552128 :=
  path (face J) hinv route10r110061 (by decide +kernel)

/-- Row (2,10), `t = 110077 + 177147z`: buyer `64926445330 + 104485552128z`. -/
def route10r110077 : Chain :=
  ⟨⟨64926445330, 104485552128⟩, 16,
    [⟨⟨54781688242, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨48039419467, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17099969140, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r110077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64926445330 104485552128 :=
  path (face J) hinv route10r110077 (by decide +kernel)

/-- Row (2,10), `t = 110156 + 177147z`: buyer `64973041426 + 104485552128z`. -/
def route10r110156 : Chain :=
  ⟨⟨64973041426, 104485552128⟩, 16,
    [⟨⟨30836814580, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨19251271531, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨24036948082, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3802720276, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨45632643634, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r110156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64973041426 104485552128 :=
  path (face J) hinv route10r110156 (by decide +kernel)

/-- Row (2,10), `t = 110195 + 177147z`: buyer `64996044562 + 104485552128z`. -/
def route10r110195 : Chain :=
  ⟨⟨64996044562, 104485552128⟩, 16,
    [⟨⟨57774261835, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨54102280852, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨48090916315, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r110195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 64996044562 104485552128 :=
  path (face J) hinv route10r110195 (by decide +kernel)

/-- Row (2,10), `t = 110257 + 177147z`: buyer `65032613650 + 104485552128z`. -/
def route10r110257 : Chain :=
  ⟨⟨65032613650, 104485552128⟩, 16,
    [⟨⟨6014746747, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1204307659, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨36088480459, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨40599541396, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨54132720724, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r110257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65032613650 104485552128 :=
  path (face J) hinv route10r110257 (by decide +kernel)

/-- Row (2,10), `t = 110288 + 177147z`: buyer `65050898194 + 104485552128z`. -/
def route10r110288 : Chain :=
  ⟨⟨65050898194, 104485552128⟩, 16,
    [⟨⟨54147940660, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6016437874, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1504109467, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1504109458, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨14455755154, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r110288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65050898194 104485552128 :=
  path (face J) hinv route10r110288 (by decide +kernel)

/-- Row (2,10), `t = 110423 + 177147z`: buyer `65130524434 + 104485552128z`. -/
def route10r110423 : Chain :=
  ⟨⟨65130524434, 104485552128⟩, 16,
    [⟨⟨24095209339, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14473449874, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r110423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65130524434 104485552128 :=
  path (face J) hinv route10r110423 (by decide +kernel)

/-- Row (2,10), `t = 110432 + 177147z`: buyer `65135832850 + 104485552128z`. -/
def route10r110432 : Chain :=
  ⟨⟨65135832850, 104485552128⟩, 16,
    [⟨⟨24097173202, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34310232946, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨14474629522, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r110432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65135832850 104485552128 :=
  path (face J) hinv route10r110432 (by decide +kernel)

/-- Row (2,10), `t = 110445 + 177147z`: buyer `65143500562 + 104485552128z`. -/
def route10r110445 : Chain :=
  ⟨⟨65143500562, 104485552128⟩, 16,
    [⟨⟨54964828594, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨36150014836, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨48200019787, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r110445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65143500562 104485552128 :=
  path (face J) hinv route10r110445 (by decide +kernel)

/-- Row (2,10), `t = 110666 + 177147z`: buyer `65273851666 + 104485552128z`. -/
def route10r110666 : Chain :=
  ⟨⟨65273851666, 104485552128⟩, 16,
    [⟨⟨30979581940, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨48296467252, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4527793810, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨25787200690, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨14505300370, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r110666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65273851666 104485552128 :=
  path (face J) hinv route10r110666 (by decide +kernel)

/-- Row (2,10), `t = 110991 + 177147z`: buyer `65465544466 + 104485552128z`. -/
def route10r110991 : Chain :=
  ⟨⟨65465544466, 104485552128⟩, 16,
    [⟨⟨61304725684, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13623272596, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨48438301771, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r110991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65465544466 104485552128 :=
  path (face J) hinv route10r110991 (by decide +kernel)

/-- Row (2,10), `t = 111014 + 177147z`: buyer `65479110418 + 104485552128z`. -/
def route10r111014 : Chain :=
  ⟨⟨65479110418, 104485552128⟩, 16,
    [⟨⟨48448339291, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r111014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65479110418 104485552128 :=
  path (face J) hinv route10r111014 (by decide +kernel)

/-- Row (2,10), `t = 111017 + 177147z`: buyer `65480879890 + 104485552128z`. -/
def route10r111017 : Chain :=
  ⟨⟨65480879890, 104485552128⟩, 16,
    [⟨⟨6056206066, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9084309067, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨14551306642, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r111017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65480879890 104485552128 :=
  path (face J) hinv route10r111017 (by decide +kernel)

/-- Row (2,10), `t = 111206 + 177147z`: buyer `65592356626 + 104485552128z`. -/
def route10r111206 : Chain :=
  ⟨⟨65592356626, 104485552128⟩, 16,
    [⟨⟨40948985323, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1822009906, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨10237246354, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6066516331, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14576079250, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r111206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65592356626 104485552128 :=
  path (face J) hinv route10r111206 (by decide +kernel)

/-- Row (2,10), `t = 111276 + 177147z`: buyer `65633644306 + 104485552128z`. -/
def route10r111276 : Chain :=
  ⟨⟨65633644306, 104485552128⟩, 16,
    [⟨⟨55378387378, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24281339860, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27316507348, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r111276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65633644306 104485552128 :=
  path (face J) hinv route10r111276 (by decide +kernel)

/-- Row (2,10), `t = 111339 + 177147z`: buyer `65670803218 + 104485552128z`. -/
def route10r111339 : Chain :=
  ⟨⟨65670803218, 104485552128⟩, 16,
    [⟨⟨55409740210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25944021019, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨36442630324, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨12147543442, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨12147543451, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r111339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65670803218 104485552128 :=
  path (face J) hinv route10r111339 (by decide +kernel)

/-- Row (2,10), `t = 111485 + 177147z`: buyer `65756917522 + 104485552128z`. -/
def route10r111485 : Chain :=
  ⟨⟨65756917522, 104485552128⟩, 16,
    [⟨⟨31208849524, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨48653890228, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18245209780, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4561302187, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨14612648338, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r111485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65756917522 104485552128 :=
  path (face J) hinv route10r111485 (by decide +kernel)

/-- Row (2,10), `t = 111609 + 177147z`: buyer `65830055698 + 104485552128z`. -/
def route10r111609 : Chain :=
  ⟨⟨65830055698, 104485552128⟩, 16,
    [⟨⟨52013871163, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨12177001387, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6088500658, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3852879346, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨48708005554, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r111609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65830055698 104485552128 :=
  path (face J) hinv route10r111609 (by decide +kernel)

/-- Row (2,10), `t = 111653 + 177147z`: buyer `65856007954 + 104485552128z`. -/
def route10r111653 : Chain :=
  ⟨⟨65856007954, 104485552128⟩, 16,
    [⟨⟨15417593083, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨24363603883, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r111653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65856007954 104485552128 :=
  path (face J) hinv route10r111653 (by decide +kernel)

/-- Row (2,10), `t = 111719 + 177147z`: buyer `65894936338 + 104485552128z`. -/
def route10r111719 : Chain :=
  ⟨⟨65894936338, 104485552128⟩, 16,
    [⟨⟨12189002770, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11570030002, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨58573276948, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨18283504114, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨14643319186, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r111719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65894936338 104485552128 :=
  path (face J) hinv route10r111719 (by decide +kernel)

/-- Row (2,10), `t = 111764 + 177147z`: buyer `65921478418 + 104485552128z`. -/
def route10r111764 : Chain :=
  ⟨⟨65921478418, 104485552128⟩, 16,
    [⟨⟨48775649716, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9145434331, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨762119515, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨14649217426, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r111764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65921478418 104485552128 :=
  path (face J) hinv route10r111764 (by decide +kernel)

/-- Row (2,10), `t = 111822 + 177147z`: buyer `65955688210 + 104485552128z`. -/
def route10r111822 : Chain :=
  ⟨⟨65955688210, 104485552128⟩, 16,
    [⟨⟨55650111922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24400480852, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18300360340, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨61763717170, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r111822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65955688210 104485552128 :=
  path (face J) hinv route10r111822 (by decide +kernel)

/-- Row (2,10), `t = 111834 + 177147z`: buyer `65962766098 + 104485552128z`. -/
def route10r111834 : Chain :=
  ⟨⟨65962766098, 104485552128⟩, 16,
    [⟨⟨55656083890, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15442586299, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨381298420, 603979776⟩, true, 26, 26⟩,
     ⟨⟨3431685844, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨24403099339, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r111834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65962766098 104485552128 :=
  path (face J) hinv route10r111834 (by decide +kernel)

/-- Row (2,10), `t = 111869 + 177147z`: buyer `65983409938 + 104485552128z`. -/
def route10r111869 : Chain :=
  ⟨⟨65983409938, 104485552128⟩, 16,
    [⟨⟨58651919947, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨135768331, 214990848⟩, true, 15, 15⟩,
     ⟨⟨54924157234, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨24410736532, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34756693300, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r111869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65983409938 104485552128 :=
  path (face J) hinv route10r111869 (by decide +kernel)

/-- Row (2,10), `t = 112009 + 177147z`: buyer `66065985298 + 104485552128z`. -/
def route10r112009 : Chain :=
  ⟨⟨66065985298, 104485552128⟩, 16,
    [⟨⟨34800189787, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨13748223124, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨24441285556, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r112009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66065985298 104485552128 :=
  path (face J) hinv route10r112009 (by decide +kernel)

/-- Row (2,10), `t = 112106 + 177147z`: buyer `66123198226 + 104485552128z`. -/
def route10r112106 : Chain :=
  ⟨⟨66123198226, 104485552128⟩, 16,
    [⟨⟨48924903259, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨14694044050, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r112106_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66123198226 104485552128 :=
  path (face J) hinv route10r112106 (by decide +kernel)

/-- Row (2,10), `t = 112254 + 177147z`: buyer `66210492178 + 104485552128z`. -/
def route10r112254 : Chain :=
  ⟨⟨66210492178, 104485552128⟩, 16,
    [⟨⟨52314462955, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨19617923602, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨3444573691, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨3061843282, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r112254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66210492178 104485552128 :=
  path (face J) hinv route10r112254 (by decide +kernel)

/-- Row (2,10), `t = 112439 + 177147z`: buyer `66319609618 + 104485552128z`. -/
def route10r112439 : Chain :=
  ⟨⟨66319609618, 104485552128⟩, 16,
    [⟨⟨55957170610, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨49070229076, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13801001842, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨6133778578, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14737691026, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r112439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66319609618 104485552128 :=
  path (face J) hinv route10r112439 (by decide +kernel)

/-- Row (2,10), `t = 112606 + 177147z`: buyer `66418110226 + 104485552128z`. -/
def route10r112606 : Chain :=
  ⟨⟨66418110226, 104485552128⟩, 16,
    [⟨⟨31522657780, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨26239253419, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨49143110194, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1093302226, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨49143110203, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r112606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66418110226 104485552128 :=
  path (face J) hinv route10r112606 (by decide +kernel)

/-- Row (2,10), `t = 112619 + 177147z`: buyer `66425777938 + 104485552128z`. -/
def route10r112619 : Chain :=
  ⟨⟨66425777938, 104485552128⟩, 16,
    [⟨⟨56046750130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6143597947, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨34989710194, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨14761283986, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r112619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66425777938 104485552128 :=
  path (face J) hinv route10r112619 (by decide +kernel)

/-- Row (2,10), `t = 112718 + 177147z`: buyer `66484170514 + 104485552128z`. -/
def route10r112718 : Chain :=
  ⟨⟨66484170514, 104485552128⟩, 16,
    [⟨⟨49191988555, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨41505740308, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨20752870132, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨23346978580, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨14774260114, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r112718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66484170514 104485552128 :=
  path (face J) hinv route10r112718 (by decide +kernel)

/-- Row (2,10), `t = 112761 + 177147z`: buyer `66509532946 + 104485552128z`. -/
def route10r112761 : Chain :=
  ⟨⟨66509532946, 104485552128⟩, 16,
    [⟨⟨35033828050, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨12302688475, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨49210754356, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r112761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66509532946 104485552128 :=
  path (face J) hinv route10r112761 (by decide +kernel)

/-- Row (2,10), `t = 112853 + 177147z`: buyer `66563796754 + 104485552128z`. -/
def route10r112853 : Chain :=
  ⟨⟨66563796754, 104485552128⟩, 16,
    [⟨⟨49250904436, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1154318068, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨14791954834, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r112853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66563796754 104485552128 :=
  path (face J) hinv route10r112853 (by decide +kernel)

/-- Row (2,10), `t = 112974 + 177147z`: buyer `66635165458 + 104485552128z`. -/
def route10r112974 : Chain :=
  ⟨⟨66635165458, 104485552128⟩, 16,
    [⟨⟨13162501819, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨12325927627, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨49303710514, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r112974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66635165458 104485552128 :=
  path (face J) hinv route10r112974 (by decide +kernel)

/-- Row (2,10), `t = 113007 + 177147z`: buyer `66654629650 + 104485552128z`. -/
def route10r113007 : Chain :=
  ⟨⟨66654629650, 104485552128⟩, 16,
    [⟨⟨56239843762, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46813676779, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨9373307284, 14693280768⟩, false, 10, 10⟩,
     ⟨⟨49318112116, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3082382011, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨15604558930, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r113007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66654629650 104485552128 :=
  path (face J) hinv route10r113007 (by decide +kernel)

/-- Row (2,10), `t = 113339 + 177147z`: buyer `66850451218 + 104485552128z`. -/
def route10r113339 : Chain :=
  ⟨⟨66850451218, 104485552128⟩, 16,
    [⟨⟨12365750395, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨49463001586, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨14855655826, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r113339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66850451218 104485552128 :=
  path (face J) hinv route10r113339 (by decide +kernel)

/-- Row (2,10), `t = 113472 + 177147z`: buyer `66928897810 + 104485552128z`. -/
def route10r113472 : Chain :=
  ⟨⟨66928897810, 104485552128⟩, 16,
    [⟨⟨23503152043, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5222922571, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨5222922715, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨24760522315, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r113472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66928897810 104485552128 :=
  path (face J) hinv route10r113472 (by decide +kernel)

/-- Row (2,10), `t = 113564 + 177147z`: buyer `66983161618 + 104485552128z`. -/
def route10r113564 : Chain :=
  ⟨⟨66983161618, 104485552128⟩, 16,
    [⟨⟨20908629019, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨24780597355, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨14885147026, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r113564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66983161618 104485552128 :=
  path (face J) hinv route10r113564 (by decide +kernel)

/-- Row (2,10), `t = 113597 + 177147z`: buyer `67002625810 + 104485552128z`. -/
def route10r113597 : Chain :=
  ⟨⟨67002625810, 104485552128⟩, 16,
    [⟨⟨59557889611, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨49575596203, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37181698930, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨12393899092, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r113597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67002625810 104485552128 :=
  path (face J) hinv route10r113597 (by decide +kernel)

/-- Row (2,10), `t = 113672 + 177147z`: buyer `67046862610 + 104485552128z`. -/
def route10r113672 : Chain :=
  ⟨⟨67046862610, 104485552128⟩, 16,
    [⟨⟨49608327412, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6201040843, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨14899302802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r113672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67046862610 104485552128 :=
  path (face J) hinv route10r113672 (by decide +kernel)

/-- Row (2,10), `t = 113715 + 177147z`: buyer `67072225042 + 104485552128z`. -/
def route10r113715 : Chain :=
  ⟨⟨67072225042, 104485552128⟩, 16,
    [⟨⟨52995338299, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨49627093195, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20936429947, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r113715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67072225042 104485552128 :=
  path (face J) hinv route10r113715 (by decide +kernel)

/-- Row (2,10), `t = 113925 + 177147z`: buyer `67196088082 + 104485552128z`. -/
def route10r113925 : Chain :=
  ⟨⟨67196088082, 104485552128⟩, 16,
    [⟨⟨56696699314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27966791314, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨15731320114, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨49718740123, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r113925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67196088082 104485552128 :=
  path (face J) hinv route10r113925 (by decide +kernel)

/-- Row (2,10), `t = 113969 + 177147z`: buyer `67222040338 + 104485552128z`. -/
def route10r113969 : Chain :=
  ⟨⟨67222040338, 104485552128⟩, 16,
    [⟨⟨56718596530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24868971163, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5901523444, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨18651728404, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨41966388658, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨14938231186, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r113969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67222040338 104485552128 :=
  path (face J) hinv route10r113969 (by decide +kernel)

/-- Row (2,10), `t = 113971 + 177147z`: buyer `67223219986 + 104485552128z`. -/
def route10r113971 : Chain :=
  ⟨⟨67223219986, 104485552128⟩, 16,
    [⟨⟨56719591858, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨49738815154, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10491781339, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨10491781330, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨2331506962, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨49738815163, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r113971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67223219986 104485552128 :=
  path (face J) hinv route10r113971 (by decide +kernel)

/-- Row (2,10), `t = 114048 + 177147z`: buyer `67268636434 + 104485552128z`. -/
def route10r114048 : Chain :=
  ⟨⟨67268636434, 104485552128⟩, 16,
    [⟨⟨56757911986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨55993971403, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨12443104756, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨55993971412, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r114048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67268636434 104485552128 :=
  path (face J) hinv route10r114048 (by decide +kernel)

/-- Row (2,10), `t = 114066 + 177147z`: buyer `67279253266 + 104485552128z`. -/
def route10r114066 : Chain :=
  ⟨⟨67279253266, 104485552128⟩, 16,
    [⟨⟨56766869938, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨63003159883, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨47252369908, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨56002808818, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨49780274482, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r114066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67279253266 104485552128 :=
  path (face J) hinv route10r114066 (by decide +kernel)

/-- Row (2,10), `t = 114079 + 177147z`: buyer `67286920978 + 104485552128z`. -/
def route10r114079 : Chain :=
  ⟨⟨67286920978, 104485552128⟩, 16,
    [⟨⟨31935003508, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨35443316395, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨7001148916, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨24892973938, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨56009191348, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r114079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67286920978 104485552128 :=
  path (face J) hinv route10r114079 (by decide +kernel)

/-- Row (2,10), `t = 114158 + 177147z`: buyer `67333517074 + 104485552128z`. -/
def route10r114158 : Chain :=
  ⟨⟨67333517074, 104485552128⟩, 16,
    [⟨⟨49820424562, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12455106139, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14963003794, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r114158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67333517074 104485552128 :=
  path (face J) hinv route10r114158 (by decide +kernel)

/-- Row (2,10), `t = 114199 + 177147z`: buyer `67357699858 + 104485552128z`. -/
def route10r114199 : Chain :=
  ⟨⟨67357699858, 104485552128⟩, 16,
    [⟨⟨56833059250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨56068107211, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨24919158763, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r114199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67357699858 104485552128 :=
  path (face J) hinv route10r114199 (by decide +kernel)

/-- Row (2,10), `t = 114205 + 177147z`: buyer `67361238802 + 104485552128z`. -/
def route10r114205 : Chain :=
  ⟨⟨67361238802, 104485552128⟩, 16,
    [⟨⟨31970275444, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨63079934635, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨876110203, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨24920468011, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨63079934644, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r114205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67361238802 104485552128 :=
  path (face J) hinv route10r114205 (by decide +kernel)

/-- Row (2,10), `t = 114245 + 177147z`: buyer `67384831762 + 104485552128z`. -/
def route10r114245 : Chain :=
  ⟨⟨67384831762, 104485552128⟩, 16,
    [⟨⟨59897628235, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨24929196283, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r114245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67384831762 104485552128 :=
  path (face J) hinv route10r114245 (by decide +kernel)

/-- Row (2,10), `t = 114337 + 177147z`: buyer `67439095570 + 104485552128z`. -/
def route10r114337 : Chain :=
  ⟨⟨67439095570, 104485552128⟩, 16,
    [⟨⟨24949271323, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r114337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67439095570 104485552128 :=
  path (face J) hinv route10r114337 (by decide +kernel)

/-- Row (2,10), `t = 114342 + 177147z`: buyer `67442044690 + 104485552128z`. -/
def route10r114342 : Chain :=
  ⟨⟨67442044690, 104485552128⟩, 16,
    [⟨⟨39965656114, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨1169548210, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨986806324, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨12475181179, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r114342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67442044690 104485552128 :=
  path (face J) hinv route10r114342 (by decide +kernel)

/-- Row (2,10), `t = 114356 + 177147z`: buyer `67450302226 + 104485552128z`. -/
def route10r114356 : Chain :=
  ⟨⟨67450302226, 104485552128⟩, 16,
    [⟨⟨49906834507, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨63163337428, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r114356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67450302226 104485552128 :=
  path (face J) hinv route10r114356 (by decide +kernel)

/-- Row (2,10), `t = 114416 + 177147z`: buyer `67485691666 + 104485552128z`. -/
def route10r114416 : Chain :=
  ⟨⟨67485691666, 104485552128⟩, 16,
    [⟨⟨59987281483, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨7899559732, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨12483254836, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r114416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67485691666 104485552128 :=
  path (face J) hinv route10r114416 (by decide +kernel)

/-- Row (2,10), `t = 114552 + 177147z`: buyer `67565907730 + 104485552128z`. -/
def route10r114552 : Chain :=
  ⟨⟨67565907730, 104485552128⟩, 16,
    [⟨⟨57008734642, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24996185812, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14060354644, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1482928084, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨28120709044, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r114552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67565907730 104485552128 :=
  path (face J) hinv route10r114552 (by decide +kernel)

/-- Row (2,10), `t = 114577 + 177147z`: buyer `67580653330 + 104485552128z`. -/
def route10r114577 : Chain :=
  ⟨⟨67580653330, 104485552128⟩, 16,
    [⟨⟨57021176242, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨50003281972, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1668658123, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨3955337650, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15821350939, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r114577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67580653330 104485552128 :=
  path (face J) hinv route10r114577 (by decide +kernel)

/-- Row (2,10), `t = 114606 + 177147z`: buyer `67597758226 + 104485552128z`. -/
def route10r114606 : Chain :=
  ⟨⟨67597758226, 104485552128⟩, 16,
    [⟨⟨53410574395, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨50015937979, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r114606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67597758226 104485552128 :=
  path (face J) hinv route10r114606 (by decide +kernel)

/-- Row (2,10), `t = 114612 + 177147z`: buyer `67601297170 + 104485552128z`. -/
def route10r114612 : Chain :=
  ⟨⟨67601297170, 104485552128⟩, 16,
    [⟨⟨40060027954, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨494568235, 764411904⟩, false, 20, 20⟩,
     ⟨⟨17804457010, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨21101578516, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨50018556466, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r114612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67601297170 104485552128 :=
  path (face J) hinv route10r114612 (by decide +kernel)

/-- Row (2,10), `t = 114644 + 177147z`: buyer `67620171538 + 104485552128z`. -/
def route10r114644 : Chain :=
  ⟨⟨67620171538, 104485552128⟩, 16,
    [⟨⟨57054519730, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25016260852, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5936475988, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨15026704786, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r114644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67620171538 104485552128 :=
  path (face J) hinv route10r114644 (by decide +kernel)

/-- Row (2,10), `t = 114714 + 177147z`: buyer `67661459218 + 104485552128z`. -/
def route10r114714 : Chain :=
  ⟨⟨67661459218, 104485552128⟩, 16,
    [⟨⟨57089356210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨56320954507, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨3520059634, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨6257883835, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r114714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67661459218 104485552128 :=
  path (face J) hinv route10r114714 (by decide +kernel)

/-- Row (2,10), `t = 114815 + 177147z`: buyer `67721031442 + 104485552128z`. -/
def route10r114815 : Chain :=
  ⟨⟨67721031442, 104485552128⟩, 16,
    [⟨⟨32141036404, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨63416859796, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨371583163, 573308928⟩, true, 18, 18⟩,
     ⟨⟨18790180660, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨12526786891, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15049118098, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r114815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67721031442 104485552128 :=
  path (face J) hinv route10r114815 (by decide +kernel)

/-- Row (2,10), `t = 114867 + 177147z`: buyer `67751702290 + 104485552128z`. -/
def route10r114867 : Chain :=
  ⟨⟨67751702290, 104485552128⟩, 16,
    [⟨⟨57165498802, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12532460500, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2349836308, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2230508683, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨15861395323, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r114867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67751702290 104485552128 :=
  path (face J) hinv route10r114867 (by decide +kernel)

/-- Row (2,10), `t = 114977 + 177147z`: buyer `67816582930 + 104485552128z`. -/
def route10r114977 : Chain :=
  ⟨⟨67816582930, 104485552128⟩, 16,
    [⟨⟨12544461883, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3136115467, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2352086587, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨15070351762, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r114977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67816582930 104485552128 :=
  path (face J) hinv route10r114977 (by decide +kernel)

/-- Row (2,10), `t = 115017 + 177147z`: buyer `67840175890 + 104485552128z`. -/
def route10r115017 : Chain :=
  ⟨⟨67840175890, 104485552128⟩, 16,
    [⟨⟨57240148402, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28234858546, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨50195304091, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r115017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67840175890 104485552128 :=
  path (face J) hinv route10r115017 (by decide +kernel)

/-- Row (2,10), `t = 115218 + 177147z`: buyer `67958730514 + 104485552128z`. -/
def route10r115218 : Chain :=
  ⟨⟨67958730514, 104485552128⟩, 16,
    [⟨⟨57340178866, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8949297844, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨50283023284, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r115218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67958730514 104485552128 :=
  path (face J) hinv route10r115218 (by decide +kernel)

/-- Row (2,10), `t = 115342 + 177147z`: buyer `68031868690 + 104485552128z`. -/
def route10r115342 : Chain :=
  ⟨⟨68031868690, 104485552128⟩, 16,
    [⟨⟨28314640468, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨25168569355, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15118193044, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨12584284651, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r115342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68031868690 104485552128 :=
  path (face J) hinv route10r115342 (by decide +kernel)

/-- Row (2,10), `t = 115382 + 177147z`: buyer `68055461650 + 104485552128z`. -/
def route10r115382 : Chain :=
  ⟨⟨68055461650, 104485552128⟩, 16,
    [⟨⟨50354595163, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15123435922, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r115382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68055461650 104485552128 :=
  path (face J) hinv route10r115382 (by decide +kernel)

/-- Row (2,10), `t = 115383 + 177147z`: buyer `68056051474 + 104485552128z`. -/
def route10r115383 : Chain :=
  ⟨⟨68056051474, 104485552128⟩, 16,
    [⟨⟨26886341323, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨25177515508, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25177515787, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21243528946, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r115383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68056051474 104485552128 :=
  path (face J) hinv route10r115383 (by decide +kernel)

/-- Row (2,10), `t = 115472 + 177147z`: buyer `68108545810 + 104485552128z`. -/
def route10r115472 : Chain :=
  ⟨⟨68108545810, 104485552128⟩, 16,
    [⟨⟨25196936203, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨393702130, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1181106379, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨15135232402, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r115472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68108545810 104485552128 :=
  path (face J) hinv route10r115472 (by decide +kernel)

/-- Row (2,10), `t = 115616 + 177147z`: buyer `68193480466 + 104485552128z`. -/
def route10r115616 : Chain :=
  ⟨⟨68193480466, 104485552128⟩, 16,
    [⟨⟨57538249138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25228358002, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11973615220, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨31929640498, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨15154106770, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r115616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68193480466 104485552128 :=
  path (face J) hinv route10r115616 (by decide +kernel)

/-- Row (2,10), `t = 115656 + 177147z`: buyer `68217073426 + 104485552128z`. -/
def route10r115656 : Chain :=
  ⟨⟨68217073426, 104485552128⟩, 16,
    [⟨⟨57558155698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨31940687323, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨63881374708, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨1894918708, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨25237086283, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r115656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68217073426 104485552128 :=
  path (face J) hinv route10r115656 (by decide +kernel)

/-- Row (2,10), `t = 115686 + 177147z`: buyer `68234768146 + 104485552128z`. -/
def route10r115686 : Chain :=
  ⟨⟨68234768146, 104485552128⟩, 16,
    [⟨⟨57573085618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12621816244, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2366590546, 3623878656⟩, false, 27, 27⟩], 16⟩

theorem row10r115686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68234768146 104485552128 :=
  path (face J) hinv route10r115686 (by decide +kernel)

/-- Row (2,10), `t = 115704 + 177147z`: buyer `68245384978 + 104485552128z`. -/
def route10r115704 : Chain :=
  ⟨⟨68245384978, 104485552128⟩, 16,
    [⟨⟨57582043570, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8987046580, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨50495120434, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r115704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68245384978 104485552128 :=
  path (face J) hinv route10r115704 (by decide +kernel)

/-- Row (2,10), `t = 115902 + 177147z`: buyer `68362170130 + 104485552128z`. -/
def route10r115902 : Chain :=
  ⟨⟨68362170130, 104485552128⟩, 16,
    [⟨⟨54014554171, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10669541563, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨28452110347, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨21339083314, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨50581530379, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r115902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68362170130 104485552128 :=
  path (face J) hinv route10r115902 (by decide +kernel)

/-- Row (2,10), `t = 116064 + 177147z`: buyer `68457721618 + 104485552128z`. -/
def route10r116064 : Chain :=
  ⟨⟨68457721618, 104485552128⟩, 16,
    [⟨⟨54090051643, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨25326114715, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r116064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68457721618 104485552128 :=
  path (face J) hinv route10r116064 (by decide +kernel)

/-- Row (2,10), `t = 116109 + 177147z`: buyer `68484263698 + 104485552128z`. -/
def route10r116109 : Chain :=
  ⟨⟨68484263698, 104485552128⟩, 16,
    [⟨⟨57783597490, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28502925778, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨19001950219, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨50671868059, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r116109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68484263698 104485552128 :=
  path (face J) hinv route10r116109 (by decide +kernel)

/-- Row (2,10), `t = 116310 + 177147z`: buyer `68602818322 + 104485552128z`. -/
def route10r116310 : Chain :=
  ⟨⟨68602818322, 104485552128⟩, 16,
    [⟨⟨48181951963, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9517422610, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨50759587252, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r116310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68602818322 104485552128 :=
  path (face J) hinv route10r116310 (by decide +kernel)

/-- Row (2,10), `t = 116313 + 177147z`: buyer `68604587794 + 104485552128z`. -/
def route10r116313 : Chain :=
  ⟨⟨68604587794, 104485552128⟩, 16,
    [⟨⟨40654570546, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨66996667, 102036672⟩, false, 6, 6⟩,
     ⟨⟨9517667995, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3387880882, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨50760896491, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r116313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68604587794 104485552128 :=
  path (face J) hinv route10r116313 (by decide +kernel)

/-- Row (2,10), `t = 116382 + 177147z`: buyer `68645285650 + 104485552128z`. -/
def route10r116382 : Chain :=
  ⟨⟨68645285650, 104485552128⟩, 16,
    [⟨⟨57919459762, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20339343892, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6779781298, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨50791009051, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r116382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68645285650 104485552128 :=
  path (face J) hinv route10r116382 (by decide +kernel)

/-- Row (2,10), `t = 116521 + 177147z`: buyer `68727271186 + 104485552128z`. -/
def route10r116521 : Chain :=
  ⟨⟨68727271186, 104485552128⟩, 16,
    [⟨⟨57988635058, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21453048523, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨25425835291, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨54303029083, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r116521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68727271186 104485552128 :=
  path (face J) hinv route10r116521 (by decide +kernel)

/-- Row (2,10), `t = 116523 + 177147z`: buyer `68728450834 + 104485552128z`. -/
def route10r116523 : Chain :=
  ⟨⟨68728450834, 104485552128⟩, 16,
    [⟨⟨57989630386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27151980571, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨6033773458, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3393997579, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨25426271755, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28604555668, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r116523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68728450834 104485552128 :=
  path (face J) hinv route10r116523 (by decide +kernel)

/-- Row (2,10), `t = 116530 + 177147z`: buyer `68732579602 + 104485552128z`. -/
def route10r116530 : Chain :=
  ⟨⟨68732579602, 104485552128⟩, 16,
    [⟨⟨57993114034, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6356949787, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r116530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68732579602 104485552128 :=
  path (face J) hinv route10r116530 (by decide +kernel)

/-- Row (2,10), `t = 116534 + 177147z`: buyer `68734938898 + 104485552128z`. -/
def route10r116534 : Chain :=
  ⟨⟨68734938898, 104485552128⟩, 16,
    [⟨⟨57995104690, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12233342395, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨50857343956, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19071503947, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨15274430866, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r116534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68734938898 104485552128 :=
  path (face J) hinv route10r116534 (by decide +kernel)

/-- Row (2,10), `t = 116544 + 177147z`: buyer `68740837138 + 104485552128z`. -/
def route10r116544 : Chain :=
  ⟨⟨68740837138, 104485552128⟩, 16,
    [⟨⟨12715427026, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨38146281076, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r116544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68740837138 104485552128 :=
  path (face J) hinv route10r116544 (by decide +kernel)

/-- Row (2,10), `t = 116606 + 177147z`: buyer `68777406226 + 104485552128z`. -/
def route10r116606 : Chain :=
  ⟨⟨68777406226, 104485552128⟩, 16,
    [⟨⟨58030936498, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16101523540, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6361095700, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6361095691, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨15283868050, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r116606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68777406226 104485552128 :=
  path (face J) hinv route10r116606 (by decide +kernel)

/-- Row (2,10), `t = 116647 + 177147z`: buyer `68801589010 + 104485552128z`. -/
def route10r116647 : Chain :=
  ⟨⟨68801589010, 104485552128⟩, 16,
    [⟨⟨25453329364, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨38179994059, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨20385656020, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨9544998475, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨32214369979, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r116647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68801589010 104485552128 :=
  path (face J) hinv route10r116647 (by decide +kernel)

/-- Row (2,10), `t = 116810 + 177147z`: buyer `68897730322 + 104485552128z`. -/
def route10r116810 : Chain :=
  ⟨⟨68897730322, 104485552128⟩, 16,
    [⟨⟨61242426955, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨32259385522, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨16129692811, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨5376564235, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨50977794196, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r116810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68897730322 104485552128 :=
  path (face J) hinv route10r116810 (by decide +kernel)

/-- Row (2,10), `t = 116885 + 177147z`: buyer `68941967122 + 104485552128z`. -/
def route10r116885 : Chain :=
  ⟨⟨68941967122, 104485552128⟩, 16,
    [⟨⟨51010525234, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15320437138, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r116885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68941967122 104485552128 :=
  path (face J) hinv route10r116885 (by decide +kernel)

/-- Row (2,10), `t = 116926 + 177147z`: buyer `68966149906 + 104485552128z`. -/
def route10r116926 : Chain :=
  ⟨⟨68966149906, 104485552128⟩, 16,
    [⟨⟨58190188978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25514209099, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨48437131348, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨54491772763, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r116926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 68966149906 104485552128 :=
  path (face J) hinv route10r116926 (by decide +kernel)

/-- Row (2,10), `t = 117218 + 177147z`: buyer `69138378514 + 104485552128z`. -/
def route10r117218 : Chain :=
  ⟨⟨69138378514, 104485552128⟩, 16,
    [⟨⟨51155851060, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨569040148, 859963392⟩, false, 17, 17⟩,
     ⟨⟨15364084114, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r117218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69138378514 104485552128 :=
  path (face J) hinv route10r117218 (by decide +kernel)

/-- Row (2,10), `t = 117583 + 177147z`: buyer `69353664274 + 104485552128z`. -/
def route10r117583 : Chain :=
  ⟨⟨69353664274, 104485552128⟩, 16,
    [⟨⟨32915899252, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨18265985650, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨19243178299, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨51315142132, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r117583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69353664274 104485552128 :=
  path (face J) hinv route10r117583 (by decide +kernel)

/-- Row (2,10), `t = 117610 + 177147z`: buyer `69369589522 + 104485552128z`. -/
def route10r117610 : Chain :=
  ⟨⟨69369589522, 104485552128⟩, 16,
    [⟨⟨32923457524, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨25663462651, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27405269938, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨18270179956, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r117610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69369589522 104485552128 :=
  path (face J) hinv route10r117610 (by decide +kernel)

/-- Row (2,10), `t = 117630 + 177147z`: buyer `69381386002 + 104485552128z`. -/
def route10r117630 : Chain :=
  ⟨⟨69381386002, 104485552128⟩, 16,
    [⟨⟨58540544434, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12833913394, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨38501740180, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨57752610283, 86973087744⟩, true, 30, 30⟩], 16⟩

theorem row10r117630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69381386002 104485552128 :=
  path (face J) hinv route10r117630 (by decide +kernel)

/-- Row (2,10), `t = 117701 + 177147z`: buyer `69423263506 + 104485552128z`. -/
def route10r117701 : Chain :=
  ⟨⟨69423263506, 104485552128⟩, 16,
    [⟨⟨61709567563, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨48758177035, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨51366639124, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25683319540, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨36568632628, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r117701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69423263506 104485552128 :=
  path (face J) hinv route10r117701 (by decide +kernel)

/-- Row (2,10), `t = 117839 + 177147z`: buyer `69504659218 + 104485552128z`. -/
def route10r117839 : Chain :=
  ⟨⟨69504659218, 104485552128⟩, 16,
    [⟨⟨58644556210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨65087124850, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨51426864091, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨15445479826, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r117839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69504659218 104485552128 :=
  path (face J) hinv route10r117839 (by decide +kernel)

/-- Row (2,10), `t = 117853 + 177147z`: buyer `69512916754 + 104485552128z`. -/
def route10r117853 : Chain :=
  ⟨⟨69512916754, 104485552128⟩, 16,
    [⟨⟨58651523506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨51432973876, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37670635, 56623104⟩, false, 21, 21⟩,
     ⟨⟨51432973867, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18307928692, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r117853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69512916754 104485552128 :=
  path (face J) hinv route10r117853 (by decide +kernel)

/-- Row (2,10), `t = 117909 + 177147z`: buyer `69545946898 + 104485552128z`. -/
def route10r117909 : Chain :=
  ⟨⟨69545946898, 104485552128⟩, 16,
    [⟨⟨48844341307, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18316628011, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨12864353275, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨12211085332, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨38593059796, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r117909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69545946898 104485552128 :=
  path (face J) hinv route10r117909 (by decide +kernel)

/-- Row (2,10), `t = 117929 + 177147z`: buyer `69557743378 + 104485552128z`. -/
def route10r117929 : Chain :=
  ⟨⟨69557743378, 104485552128⟩, 16,
    [⟨⟨25733070667, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19299802699, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨15457276306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r117929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69557743378 104485552128 :=
  path (face J) hinv route10r117929 (by decide +kernel)

/-- Row (2,10), `t = 117981 + 177147z`: buyer `69588414226 + 104485552128z`. -/
def route10r117981 : Chain :=
  ⟨⟨69588414226, 104485552128⟩, 16,
    [⟨⟨58715224498, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25744417426, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨763658866, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨16291389106, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨65165556619, 97844723712⟩, true, 27, 27⟩], 16⟩

theorem row10r117981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69588414226 104485552128 :=
  path (face J) hinv route10r117981 (by decide +kernel)

/-- Row (2,10), `t = 117990 + 177147z`: buyer `69593722642 + 104485552128z`. -/
def route10r117990 : Chain :=
  ⟨⟨69593722642, 104485552128⟩, 16,
    [⟨⟨36658421803, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨32585263723, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5430877300, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨6436595323, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r117990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69593722642 104485552128 :=
  path (face J) hinv route10r117990 (by decide +kernel)

/-- Row (2,10), `t = 118037 + 177147z`: buyer `69621444370 + 104485552128z`. -/
def route10r118037 : Chain :=
  ⟨⟨69621444370, 104485552128⟩, 16,
    [⟨⟨58743093682, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨51513274036, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4074780466, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨15471432082, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r118037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69621444370 104485552128 :=
  path (face J) hinv route10r118037 (by decide +kernel)

/-- Row (2,10), `t = 118172 + 177147z`: buyer `69701070610 + 104485552128z`. -/
def route10r118172 : Chain :=
  ⟨⟨69701070610, 104485552128⟩, 16,
    [⟨⟨33080781556, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨51572189908, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3059580628, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨430253515, 644972544⟩, true, 15, 15⟩,
     ⟨⟨15489126802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r118172_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69701070610 104485552128 :=
  path (face J) hinv route10r118172 (by decide +kernel)

/-- Row (2,10), `t = 118465 + 177147z`: buyer `69873889042 + 104485552128z`. -/
def route10r118465 : Chain :=
  ⟨⟨69873889042, 104485552128⟩, 16,
    [⟨⟨32716443700, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨25850029618, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨43621924978, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨10905481234, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r118465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69873889042 104485552128 :=
  path (face J) hinv route10r118465 (by decide +kernel)

/-- Row (2,10), `t = 118523 + 177147z`: buyer `69908098834 + 104485552128z`. -/
def route10r118523 : Chain :=
  ⟨⟨69908098834, 104485552128⟩, 16,
    [⟨⟨51725371186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7273880308, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨15535133074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r118523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69908098834 104485552128 :=
  path (face J) hinv route10r118523 (by decide +kernel)

/-- Row (2,10), `t = 118613 + 177147z`: buyer `69961182994 + 104485552128z`. -/
def route10r118613 : Chain :=
  ⟨⟨69961182994, 104485552128⟩, 16,
    [⟨⟨25882324219, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15546929554, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r118613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 69961182994 104485552128 :=
  path (face J) hinv route10r118613 (by decide +kernel)

/-- Row (2,10), `t = 118739 + 177147z`: buyer `70035500818 + 104485552128z`. -/
def route10r118739 : Chain :=
  ⟨⟨70035500818, 104485552128⟩, 16,
    [⟨⟨59092453810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12464814475, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨25909818292, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12954909268, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨432317899, 644972544⟩, true, 15, 15⟩,
     ⟨⟨15563444626, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r118739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70035500818 104485552128 :=
  path (face J) hinv route10r118739 (by decide +kernel)

/-- Row (2,10), `t = 118784 + 177147z`: buyer `70062042898 + 104485552128z`. -/
def route10r118784 : Chain :=
  ⟨⟨70062042898, 104485552128⟩, 16,
    [⟨⟨12959818804, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨341713972, 509607936⟩, false, 21, 21⟩,
     ⟨⟨36905108914, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨15569342866, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r118784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70062042898 104485552128 :=
  path (face J) hinv route10r118784 (by decide +kernel)

/-- Row (2,10), `t = 118928 + 177147z`: buyer `70146977554 + 104485552128z`. -/
def route10r118928 : Chain :=
  ⟨⟨70146977554, 104485552128⟩, 16,
    [⟨⟨51902118811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21896206516, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1368512875, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨15588217234, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r118928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70146977554 104485552128 :=
  path (face J) hinv route10r118928 (by decide +kernel)

/-- Row (2,10), `t = 119181 + 177147z`: buyer `70296203026 + 104485552128z`. -/
def route10r119181 : Chain :=
  ⟨⟨70296203026, 104485552128⟩, 16,
    [⟨⟨52012531531, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨58514097970, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r119181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70296203026 104485552128 :=
  path (face J) hinv route10r119181 (by decide +kernel)

/-- Row (2,10), `t = 119221 + 177147z`: buyer `70319795986 + 104485552128z`. -/
def route10r119221 : Chain :=
  ⟨⟨70319795986, 104485552128⟩, 16,
    [⟨⟨37040880187, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨27780660082, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨6945165019, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1302218443, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨52029988084, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r119221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70319795986 104485552128 :=
  path (face J) hinv route10r119221 (by decide +kernel)

/-- Row (2,10), `t = 119268 + 177147z`: buyer `70347517714 + 104485552128z`. -/
def route10r119268 : Chain :=
  ⟨⟨70347517714, 104485552128⟩, 16,
    [⟨⟨59355718066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13012624882, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10979402203, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨58556811979, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r119268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70347517714 104485552128 :=
  path (face J) hinv route10r119268 (by decide +kernel)

/-- Row (2,10), `t = 119319 + 177147z`: buyer `70377598738 + 104485552128z`. -/
def route10r119319 : Chain :=
  ⟨⟨70377598738, 104485552128⟩, 16,
    [⟨⟨59381098930, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨65904582619, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨6509094580, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9763641748, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨68728123, 102036672⟩, true, 6, 6⟩,
     ⟨⟨12357109243, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r119319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70377598738 104485552128 :=
  path (face J) hinv route10r119319 (by decide +kernel)

/-- Row (2,10), `t = 119342 + 177147z`: buyer `70391164690 + 104485552128z`. -/
def route10r119342 : Chain :=
  ⟨⟨70391164690, 104485552128⟩, 16,
    [⟨⟨59392545202, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13020698539, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15642481042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r119342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70391164690 104485552128 :=
  path (face J) hinv route10r119342 (by decide +kernel)

/-- Row (2,10), `t = 119405 + 177147z`: buyer `70428323602 + 104485552128z`. -/
def route10r119405 : Chain :=
  ⟨⟨70428323602, 104485552128⟩, 16,
    [⟨⟨52110288244, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨579656980, 859963392⟩, false, 17, 17⟩,
     ⟨⟨15650738578, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r119405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70428323602 104485552128 :=
  path (face J) hinv route10r119405 (by decide +kernel)

/-- Row (2,10), `t = 119707 + 177147z`: buyer `70606450450 + 104485552128z`. -/
def route10r119707 : Chain :=
  ⟨⟨70606450450, 104485552128⟩, 16,
    [⟨⟨37191875131, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨612211915, 905969664⟩, false, 25, 25⟩,
     ⟨⟨52242085234, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r119707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70606450450 104485552128 :=
  path (face J) hinv route10r119707 (by decide +kernel)

/-- Row (2,10), `t = 119727 + 177147z`: buyer `70618246930 + 104485552128z`. -/
def route10r119727 : Chain :=
  ⟨⟨70618246930, 104485552128⟩, 16,
    [⟨⟨52250813515, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39188110132, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨66129935851, 97844723712⟩, true, 27, 27⟩], 16⟩

theorem row10r119727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70618246930 104485552128 :=
  path (face J) hinv route10r119727 (by decide +kernel)

/-- Row (2,10), `t = 119747 + 177147z`: buyer `70630043410 + 104485552128z`. -/
def route10r119747 : Chain :=
  ⟨⟨70630043410, 104485552128⟩, 16,
    [⟨⟨52259541787, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨47086695604, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨15695565202, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r119747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70630043410 104485552128 :=
  path (face J) hinv route10r119747 (by decide +kernel)

/-- Row (2,10), `t = 119753 + 177147z`: buyer `70633582354 + 104485552128z`. -/
def route10r119753 : Chain :=
  ⟨⟨70633582354, 104485552128⟩, 16,
    [⟨⟨62785406539, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨96891058, 143327232⟩, true, 16, 16⟩,
     ⟨⟨9301541716, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨52262160274, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r119753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70633582354 104485552128 :=
  path (face J) hinv route10r119753 (by decide +kernel)

/-- Row (2,10), `t = 119797 + 177147z`: buyer `70659534610 + 104485552128z`. -/
def route10r119797 : Chain :=
  ⟨⟨70659534610, 104485552128⟩, 16,
    [⟨⟨26140681243, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27914877874, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨18609918580, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r119797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70659534610 104485552128 :=
  path (face J) hinv route10r119797 (by decide +kernel)

/-- Row (2,10), `t = 119932 + 177147z`: buyer `70739160850 + 104485552128z`. -/
def route10r119932 : Chain :=
  ⟨⟨70739160850, 104485552128⟩, 16,
    [⟨⟨59686166962, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14921541739, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨66243164788, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨517524724, 764411904⟩, true, 20, 20⟩,
     ⟨⟨26170139179, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r119932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70739160850 104485552128 :=
  path (face J) hinv route10r119932 (by decide +kernel)

/-- Row (2,10), `t = 120015 + 177147z`: buyer `70788116242 + 104485552128z`. -/
def route10r120015 : Chain :=
  ⟨⟨70788116242, 104485552128⟩, 16,
    [⟨⟨33596703604, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨49716756532, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9820593883, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨58923563284, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨26188250356, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r120015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70788116242 104485552128 :=
  path (face J) hinv route10r120015 (by decide +kernel)

/-- Row (2,10), `t = 120033 + 177147z`: buyer `70798733074 + 104485552128z`. -/
def route10r120033 : Chain :=
  ⟨⟨70798733074, 104485552128⟩, 16,
    [⟨⟨24862106539, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨5524912459, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9822066859, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3274022260, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r120033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70798733074 104485552128 :=
  path (face J) hinv route10r120033 (by decide +kernel)

/-- Row (2,10), `t = 120041 + 177147z`: buyer `70803451666 + 104485552128z`. -/
def route10r120041 : Chain :=
  ⟨⟨70803451666, 104485552128⟩, 16,
    [⟨⟨62936401483, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨26193923659, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨66303369460, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r120041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70803451666 104485552128 :=
  path (face J) hinv route10r120041 (by decide +kernel)

/-- Row (2,10), `t = 120112 + 177147z`: buyer `70845329170 + 104485552128z`. -/
def route10r120112 : Chain :=
  ⟨⟨70845329170, 104485552128⟩, 16,
    [⟨⟨59775746482, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58971186955, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨14742796564, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨52418832859, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r120112_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70845329170 104485552128 :=
  path (face J) hinv route10r120112 (by decide +kernel)

/-- Row (2,10), `t = 120291 + 177147z`: buyer `70950907666 + 104485552128z`. -/
def route10r120291 : Chain :=
  ⟨⟨70950907666, 104485552128⟩, 16,
    [⟨⟨59864828338, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26248475467, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19686356596, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨22147151122, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨29529534907, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r120291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70950907666 104485552128 :=
  path (face J) hinv route10r120291 (by decide +kernel)

/-- Row (2,10), `t = 120322 + 177147z`: buyer `70969192210 + 104485552128z`. -/
def route10r120322 : Chain :=
  ⟨⟨70969192210, 104485552128⟩, 16,
    [⟨⟨66458575963, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨14018605867, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2769107275, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨615357172, 905969664⟩, true, 25, 25⟩,
     ⟨⟨6563809972, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r120322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70969192210 104485552128 :=
  path (face J) hinv route10r120322 (by decide +kernel)

/-- Row (2,10), `t = 120438 + 177147z`: buyer `71037611794 + 104485552128z`. -/
def route10r120438 : Chain :=
  ⟨⟨71037611794, 104485552128⟩, 16,
    [⟨⟨59937984946, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26280551890, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r120438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71037611794 104485552128 :=
  path (face J) hinv route10r120438 (by decide +kernel)

/-- Row (2,10), `t = 120530 + 177147z`: buyer `71091875602 + 104485552128z`. -/
def route10r120530 : Chain :=
  ⟨⟨71091875602, 104485552128⟩, 16,
    [⟨⟨33740870644, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨26300626930, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15798194578, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r120530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71091875602 104485552128 :=
  path (face J) hinv route10r120530 (by decide +kernel)

/-- Row (2,10), `t = 120543 + 177147z`: buyer `71099543314 + 104485552128z`. -/
def route10r120543 : Chain :=
  ⟨⟨71099543314, 104485552128⟩, 16,
    [⟨⟨59990239666, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11096773714, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨52606927243, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r120543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71099543314 104485552128 :=
  path (face J) hinv route10r120543 (by decide +kernel)

/-- Row (2,10), `t = 120586 + 177147z`: buyer `71124905746 + 104485552128z`. -/
def route10r120586 : Chain :=
  ⟨⟨71124905746, 104485552128⟩, 16,
    [⟨⟨60011639218, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨52625693035, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨52625693044, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r120586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71124905746 104485552128 :=
  path (face J) hinv route10r120586 (by decide +kernel)

/-- Row (2,10), `t = 120681 + 177147z`: buyer `71180939026 + 104485552128z`. -/
def route10r120681 : Chain :=
  ⟨⟨71180939026, 104485552128⟩, 16,
    [⟨⟨52667152363, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r120681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71180939026 104485552128 :=
  path (face J) hinv route10r120681 (by decide +kernel)

/-- Row (2,10), `t = 120772 + 177147z`: buyer `71234613010 + 104485552128z`. -/
def route10r120772 : Chain :=
  ⟨⟨71234613010, 104485552128⟩, 16,
    [⟨⟨60104204722, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14823806068, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨19765074763, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨13176716491, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨66707127316, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r120772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71234613010 104485552128 :=
  path (face J) hinv route10r120772 (by decide +kernel)

/-- Row (2,10), `t = 121001 + 177147z`: buyer `71369682706 + 104485552128z`. -/
def route10r121001 : Chain :=
  ⟨⟨71369682706, 104485552128⟩, 16,
    [⟨⟨14851913851, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨39605103604, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13201701202, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r121001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71369682706 104485552128 :=
  path (face J) hinv route10r121001 (by decide +kernel)

/-- Row (2,10), `t = 121178 + 177147z`: buyer `71474081554 + 104485552128z`. -/
def route10r121178 : Chain :=
  ⟨⟨71474081554, 104485552128⟩, 16,
    [⟨⟨52884050068, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨826313275, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨22310458516, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨15883129234, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r121178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71474081554 104485552128 :=
  path (face J) hinv route10r121178 (by decide +kernel)

/-- Row (2,10), `t = 121500 + 177147z`: buyer `71664004882 + 104485552128z`. -/
def route10r121500 : Chain :=
  ⟨⟨71664004882, 104485552128⟩, 16,
    [⟨⟨60466504114, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14913161812, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨29826323668, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨19884215755, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨53024575339, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r121500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71664004882 104485552128 :=
  path (face J) hinv route10r121500 (by decide +kernel)

/-- Row (2,10), `t = 121520 + 177147z`: buyer `71675801362 + 104485552128z`. -/
def route10r121520 : Chain :=
  ⟨⟨71675801362, 104485552128⟩, 16,
    [⟨⟨34018007284, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨53033303611, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1242968050, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨15927955858, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r121520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71675801362 104485552128 :=
  path (face J) hinv route10r121520 (by decide +kernel)

/-- Row (2,10), `t = 121583 + 177147z`: buyer `71712960274 + 104485552128z`. -/
def route10r121583 : Chain :=
  ⟨⟨71712960274, 104485552128⟩, 16,
    [⟨⟨60507810226, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨53060797684, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26530398676, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15936213394, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r121583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71712960274 104485552128 :=
  path (face J) hinv route10r121583 (by decide +kernel)

/-- Row (2,10), `t = 121632 + 177147z`: buyer `71741861650 + 104485552128z`. -/
def route10r121632 : Chain :=
  ⟨⟨71741861650, 104485552128⟩, 16,
    [⟨⟨42513695794, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨4976454484, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨53082181972, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r121632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71741861650 104485552128 :=
  path (face J) hinv route10r121632 (by decide +kernel)

/-- Row (2,10), `t = 121678 + 177147z`: buyer `71768993554 + 104485552128z`. -/
def route10r121678 : Chain :=
  ⟨⟨71768993554, 104485552128⟩, 16,
    [⟨⟨34062237172, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨28353182635, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨14935009780, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨53102257012, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r121678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71768993554 104485552128 :=
  path (face J) hinv route10r121678 (by decide +kernel)

/-- Row (2,10), `t = 121747 + 177147z`: buyer `71809691410 + 104485552128z`. -/
def route10r121747 : Chain :=
  ⟨⟨71809691410, 104485552128⟩, 16,
    [⟨⟨60589427122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨50434241419, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6641546194, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨29886957883, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r121747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71809691410 104485552128 :=
  path (face J) hinv route10r121747 (by decide +kernel)

/-- Row (2,10), `t = 121773 + 177147z`: buyer `71825026834 + 104485552128z`. -/
def route10r121773 : Chain :=
  ⟨⟨71825026834, 104485552128⟩, 16,
    [⟨⟨53143716331, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r121773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71825026834 104485552128 :=
  path (face J) hinv route10r121773 (by decide +kernel)

/-- Row (2,10), `t = 121984 + 177147z`: buyer `71949479698 + 104485552128z`. -/
def route10r121984 : Chain :=
  ⟨⟨71949479698, 104485552128⟩, 16,
    [⟨⟨60707373490, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26617899826, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18949657204, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r121984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 71949479698 104485552128 :=
  path (face J) hinv route10r121984 (by decide +kernel)

/-- Row (2,10), `t = 122083 + 177147z`: buyer `72007872274 + 104485552128z`. -/
def route10r122083 : Chain :=
  ⟨⟨72007872274, 104485552128⟩, 16,
    [⟨⟨34175611252, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨28447554475, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨53279004619, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨67431240244, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r122083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72007872274 104485552128 :=
  path (face J) hinv route10r122083 (by decide +kernel)

/-- Row (2,10), `t = 122162 + 177147z`: buyer `72054468370 + 104485552128z`. -/
def route10r122162 : Chain :=
  ⟨⟨72054468370, 104485552128⟩, 16,
    [⟨⟨60795957682, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37954617076, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨59977666324, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨26656740667, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r122162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72054468370 104485552128 :=
  path (face J) hinv route10r122162 (by decide +kernel)

/-- Row (2,10), `t = 122164 + 177147z`: buyer `72055648018 + 104485552128z`. -/
def route10r122164 : Chain :=
  ⟨⟨72055648018, 104485552128⟩, 16,
    [⟨⟨25303492306, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨14233214386, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨16868994868, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨53314354162, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r122164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72055648018 104485552128 :=
  path (face J) hinv route10r122164 (by decide +kernel)

/-- Row (2,10), `t = 122176 + 177147z`: buyer `72062725906 + 104485552128z`. -/
def route10r122176 : Chain :=
  ⟨⟨72062725906, 104485552128⟩, 16,
    [⟨⟨60802924978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨59984540011, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13329897778, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨59984540020, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r122176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72062725906 104485552128 :=
  path (face J) hinv route10r122176 (by decide +kernel)

/-- Row (2,10), `t = 122193 + 177147z`: buyer `72072752914 + 104485552128z`. -/
def route10r122193 : Chain :=
  ⟨⟨72072752914, 104485552128⟩, 16,
    [⟨⟨60811385266, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39995257618, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3332938123, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨26663505076, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨33745998619, 48922361856⟩, true, 26, 26⟩], 16⟩

theorem row10r122193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72072752914 104485552128 :=
  path (face J) hinv route10r122193 (by decide +kernel)

/-- Row (2,10), `t = 122217 + 177147z`: buyer `72086908690 + 104485552128z`. -/
def route10r122217 : Chain :=
  ⟨⟨72086908690, 104485552128⟩, 16,
    [⟨⟨60823329202, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33752626651, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨67505253364, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨2002414132, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨3333592756, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r122217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72086908690 104485552128 :=
  path (face J) hinv route10r122217 (by decide +kernel)

/-- Row (2,10), `t = 122435 + 177147z`: buyer `72215490322 + 104485552128z`. -/
def route10r122435 : Chain :=
  ⟨⟨72215490322, 104485552128⟩, 16,
    [⟨⟨64191546955, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨70522939, 102036672⟩, false, 6, 6⟩,
     ⟨⟨22541887252, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨26716311163, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r122435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72215490322 104485552128 :=
  path (face J) hinv route10r122435 (by decide +kernel)

/-- Row (2,10), `t = 122497 + 177147z`: buyer `72252059410 + 104485552128z`. -/
def route10r122497 : Chain :=
  ⟨⟨72252059410, 104485552128⟩, 16,
    [⟨⟨53459679988, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1409581387, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨20047379995, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r122497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72252059410 104485552128 :=
  path (face J) hinv route10r122497 (by decide +kernel)

/-- Row (2,10), `t = 122612 + 177147z`: buyer `72319889170 + 104485552128z`. -/
def route10r122612 : Chain :=
  ⟨⟨72319889170, 104485552128⟩, 16,
    [⟨⟨34323697396, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨53509867579, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨67723426162, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r122612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72319889170 104485552128 :=
  path (face J) hinv route10r122612 (by decide +kernel)

/-- Row (2,10), `t = 122724 + 177147z`: buyer `72385949458 + 104485552128z`. -/
def route10r122724 : Chain :=
  ⟨⟨72385949458, 104485552128⟩, 16,
    [⟨⟨61075644850, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨53558745931, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1588717684, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨53558745940, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r122724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72385949458 104485552128 :=
  path (face J) hinv route10r122724 (by decide +kernel)

/-- Row (2,10), `t = 122804 + 177147z`: buyer `72433135378 + 104485552128z`. -/
def route10r122804 : Chain :=
  ⟨⟨72433135378, 104485552128⟩, 16,
    [⟨⟨64385009227, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨30146432788, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨53593659028, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨38154079540, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r122804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72433135378 104485552128 :=
  path (face J) hinv route10r122804 (by decide +kernel)

/-- Row (2,10), `t = 122997 + 177147z`: buyer `72546971410 + 104485552128z`. -/
def route10r122997 : Chain :=
  ⟨⟨72546971410, 104485552128⟩, 16,
    [⟨⟨28660531915, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨14330265931, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨26838943444, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨53677886932, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r122997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72546971410 104485552128 :=
  path (face J) hinv route10r122997 (by decide +kernel)

/-- Row (2,10), `t = 123018 + 177147z`: buyer `72559357714 + 104485552128z`. -/
def route10r123018 : Chain :=
  ⟨⟨72559357714, 104485552128⟩, 16,
    [⟨⟨14332712635, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3355440715, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨11324612530, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨26843525812, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r123018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72559357714 104485552128 :=
  path (face J) hinv route10r123018 (by decide +kernel)

/-- Row (2,10), `t = 123230 + 177147z`: buyer `72684400402 + 104485552128z`. -/
def route10r123230 : Chain :=
  ⟨⟨72684400402, 104485552128⟩, 16,
    [⟨⟨61327462834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6722446420, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13444892884, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨60502017556, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16152088978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r123230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72684400402 104485552128 :=
  path (face J) hinv route10r123230 (by decide +kernel)

/-- Row (2,10), `t = 123302 + 177147z`: buyer `72726867730 + 104485552128z`. -/
def route10r123302 : Chain :=
  ⟨⟨72726867730, 104485552128⟩, 16,
    [⟨⟨53810993170, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7182900523, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨28731602098, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨16161526162, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r123302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72726867730 104485552128 :=
  path (face J) hinv route10r123302 (by decide +kernel)

/-- Row (2,10), `t = 123342 + 177147z`: buyer `72750460690 + 104485552128z`. -/
def route10r123342 : Chain :=
  ⟨⟨72750460690, 104485552128⟩, 16,
    [⟨⟨14370461371, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨53828449723, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r123342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72750460690 104485552128 :=
  path (face J) hinv route10r123342 (by decide +kernel)

/-- Row (2,10), `t = 123481 + 177147z`: buyer `72832446226 + 104485552128z`. -/
def route10r123481 : Chain :=
  ⟨⟨72832446226, 104485552128⟩, 16,
    [⟨⟨60625250164, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨40416833458, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨26944555627, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r123481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72832446226 104485552128 :=
  path (face J) hinv route10r123481 (by decide +kernel)

/-- Row (2,10), `t = 123589 + 177147z`: buyer `72896147218 + 104485552128z`. -/
def route10r123589 : Chain :=
  ⟨⟨72896147218, 104485552128⟩, 16,
    [⟨⟨53936243956, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4266441172, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨19198985275, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r123589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72896147218 104485552128 :=
  path (face J) hinv route10r123589 (by decide +kernel)

/-- Row (2,10), `t = 123615 + 177147z`: buyer `72911482642 + 104485552128z`. -/
def route10r123615 : Chain :=
  ⟨⟨72911482642, 104485552128⟩, 16,
    [⟨⟨61519063474, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨53947590706, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17069354875, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r123615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72911482642 104485552128 :=
  path (face J) hinv route10r123615 (by decide +kernel)

/-- Row (2,10), `t = 123653 + 177147z`: buyer `72933895954 + 104485552128z`. -/
def route10r123653 : Chain :=
  ⟨⟨72933895954, 104485552128⟩, 16,
    [⟨⟨26982087220, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨56276155, 80621568⟩, false, 12, 12⟩,
     ⟨⟨1422883531, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨25611902740, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨16207532434, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r123653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 72933895954 104485552128 :=
  path (face J) hinv route10r123653 (by decide +kernel)

/-- Row (2,10), `t = 123977 + 177147z`: buyer `73124998930 + 104485552128z`. -/
def route10r123977 : Chain :=
  ⟨⟨73124998930, 104485552128⟩, 16,
    [⟨⟨54105572539, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2031249970, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨11412894196, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨5072397355, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨16249999762, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r123977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73124998930 104485552128 :=
  path (face J) hinv route10r123977 (by decide +kernel)

/-- Row (2,10), `t = 124089 + 177147z`: buyer `73191059218 + 104485552128z`. -/
def route10r124089 : Chain :=
  ⟨⟨73191059218, 104485552128⟩, 16,
    [⟨⟨43372479538, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨11423204299, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨19276657714, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨54154450900, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r124089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73191059218 104485552128 :=
  path (face J) hinv route10r124089 (by decide +kernel)

/-- Row (2,10), `t = 124092 + 177147z`: buyer `73192828690 + 104485552128z`. -/
def route10r124092 : Chain :=
  ⟨⟨73192828690, 104485552128⟩, 16,
    [⟨⟨68540883931, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2141902603, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨6769470034, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨54155760139, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r124092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73192828690 104485552128 :=
  path (face J) hinv route10r124092 (by decide +kernel)

/-- Row (2,10), `t = 124121 + 177147z`: buyer `73209933586 + 104485552128z`. -/
def route10r124121 : Chain :=
  ⟨⟨73209933586, 104485552128⟩, 16,
    [⟨⟨54168416146, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4284806356, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨13542103828, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16268874130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r124121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73209933586 104485552128 :=
  path (face J) hinv route10r124121 (by decide +kernel)

/-- Row (2,10), `t = 124254 + 177147z`: buyer `73288380178 + 104485552128z`. -/
def route10r124254 : Chain :=
  ⟨⟨73288380178, 104485552128⟩, 16,
    [⟨⟨27113229595, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r124254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73288380178 104485552128 :=
  path (face J) hinv route10r124254 (by decide +kernel)

/-- Row (2,10), `t = 124262 + 177147z`: buyer `73293098770 + 104485552128z`. -/
def route10r124262 : Chain :=
  ⟨⟨73293098770, 104485552128⟩, 16,
    [⟨⟨65149421131, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3813043339, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨6778743796, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨38607064372, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r124262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73293098770 104485552128 :=
  path (face J) hinv route10r124262 (by decide +kernel)

/-- Row (2,10), `t = 124263 + 177147z`: buyer `73293688594 + 104485552128z`. -/
def route10r124263 : Chain :=
  ⟨⟨73293688594, 104485552128⟩, 16,
    [⟨⟨19303687531, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2144854162, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨25738250059, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨27115193458, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r124263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73293688594 104485552128 :=
  path (face J) hinv route10r124263 (by decide +kernel)

/-- Row (2,10), `t = 124283 + 177147z`: buyer `73305485074 + 104485552128z`. -/
def route10r124283 : Chain :=
  ⟨⟨73305485074, 104485552128⟩, 16,
    [⟨⟨61851503026, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3389944699, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13559778802, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10169834068, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨16290107794, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r124283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73305485074 104485552128 :=
  path (face J) hinv route10r124283 (by decide +kernel)

/-- Row (2,10), `t = 124362 + 177147z`: buyer `73352081170 + 104485552128z`. -/
def route10r124362 : Chain :=
  ⟨⟨73352081170, 104485552128⟩, 16,
    [⟨⟨61890818482, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨54273591883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨715520971, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨10176298516, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨54273591892, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r124362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73352081170 104485552128 :=
  path (face J) hinv route10r124362 (by decide +kernel)

/-- Row (2,10), `t = 124434 + 177147z`: buyer `73394548498 + 104485552128z`. -/
def route10r124434 : Chain :=
  ⟨⟨73394548498, 104485552128⟩, 16,
    [⟨⟨61926650290, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨30546570196, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨75508795, 107495424⟩, true, 14, 14⟩,
     ⟨⟨54305013691, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r124434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73394548498 104485552128 :=
  path (face J) hinv route10r124434 (by decide +kernel)

/-- Row (2,10), `t = 124441 + 177147z`: buyer `73398677266 + 104485552128z`. -/
def route10r124441 : Chain :=
  ⟨⟨73398677266, 104485552128⟩, 16,
    [⟨⟨61930133938, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27154034290, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2147926546, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨5091381451, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨22911216436, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r124441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73398677266 104485552128 :=
  path (face J) hinv route10r124441 (by decide +kernel)

/-- Row (2,10), `t = 124463 + 177147z`: buyer `73411653394 + 104485552128z`. -/
def route10r124463 : Chain :=
  ⟨⟨73411653394, 104485552128⟩, 16,
    [⟨⟨40738252267, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨2039212594, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨27158834836, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13579417387, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16313700754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r124463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73411653394 104485552128 :=
  path (face J) hinv route10r124463 (by decide +kernel)

/-- Row (2,10), `t = 124526 + 177147z`: buyer `73448812306 + 104485552128z`. -/
def route10r124526 : Chain :=
  ⟨⟨73448812306, 104485552128⟩, 16,
    [⟨⟨61972435378, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13586290939, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨38689086322, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨16321958290, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r124526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73448812306 104485552128 :=
  path (face J) hinv route10r124526 (by decide +kernel)

/-- Row (2,10), `t = 124561 + 177147z`: buyer `73469456146 + 104485552128z`. -/
def route10r124561 : Chain :=
  ⟨⟨73469456146, 104485552128⟩, 16,
    [⟨⟨61989853618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27180219124, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13590109396, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨71747515, 102036672⟩, true, 6, 6⟩,
     ⟨⟨19349980219, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r124561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73469456146 104485552128 :=
  path (face J) hinv route10r124561 (by decide +kernel)

/-- Row (2,10), `t = 124578 + 177147z`: buyer `73479483154 + 104485552128z`. -/
def route10r124578 : Chain :=
  ⟨⟨73479483154, 104485552128⟩, 16,
    [⟨⟨68809319380, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨604769419, 859963392⟩, false, 17, 17⟩,
     ⟨⟨27183928690, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨20387946484, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r124578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73479483154 104485552128 :=
  path (face J) hinv route10r124578 (by decide +kernel)

/-- Row (2,10), `t = 124625 + 177147z`: buyer `73507204882 + 104485552128z`. -/
def route10r124625 : Chain :=
  ⟨⟨73507204882, 104485552128⟩, 16,
    [⟨⟨27194184370, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨849818260, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨6798546100, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨36753602482, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨16334934418, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r124625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73507204882 104485552128 :=
  path (face J) hinv route10r124625 (by decide +kernel)

/-- Row (2,10), `t = 124705 + 177147z`: buyer `73554390802 + 104485552128z`. -/
def route10r124705 : Chain :=
  ⟨⟨73554390802, 104485552128⟩, 16,
    [⟨⟨62061517234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27211640923, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11479910932, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨25829799787, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r124705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73554390802 104485552128 :=
  path (face J) hinv route10r124705 (by decide +kernel)

/-- Row (2,10), `t = 124724 + 177147z`: buyer `73565597458 + 104485552128z`. -/
def route10r124724 : Chain :=
  ⟨⟨73565597458, 104485552128⟩, 16,
    [⟨⟨54431573716, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11481660082, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨16347910546, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r124724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73565597458 104485552128 :=
  path (face J) hinv route10r124724 (by decide +kernel)

/-- Row (2,10), `t = 124800 + 177147z`: buyer `73610424082 + 104485552128z`. -/
def route10r124800 : Chain :=
  ⟨⟨73610424082, 104485552128⟩, 16,
    [⟨⟨14540330683, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨27232370587, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r124800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73610424082 104485552128 :=
  path (face J) hinv route10r124800 (by decide +kernel)

/-- Row (2,10), `t = 124859 + 177147z`: buyer `73645223698 + 104485552128z`. -/
def route10r124859 : Chain :=
  ⟨⟨73645223698, 104485552128⟩, 16,
    [⟨⟨62138157490, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨54490489588, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1436760955, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨38792545714, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨16365605266, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r124859_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73645223698 104485552128 :=
  path (face J) hinv route10r124859 (by decide +kernel)

/-- Row (2,10), `t = 124980 + 177147z`: buyer `73716592402 + 104485552128z`. -/
def route10r124980 : Chain :=
  ⟨⟨73716592402, 104485552128⟩, 16,
    [⟨⟨54543295675, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r124980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73716592402 104485552128 :=
  path (face J) hinv route10r124980 (by decide +kernel)

/-- Row (2,10), `t = 124995 + 177147z`: buyer `73725439762 + 104485552128z`. -/
def route10r124995 : Chain :=
  ⟨⟨73725439762, 104485552128⟩, 16,
    [⟨⟨62205839794, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨61368572107, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13637460466, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17259910804, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨25889866363, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r124995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73725439762 104485552128 :=
  path (face J) hinv route10r124995 (by decide +kernel)

/-- Row (2,10), `t = 125351 + 177147z`: buyer `73935417106 + 104485552128z`. -/
def route10r125351 : Chain :=
  ⟨⟨73935417106, 104485552128⟩, 16,
    [⟨⟨65720370763, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨23078758420, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨13676301307, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r125351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73935417106 104485552128 :=
  path (face J) hinv route10r125351 (by decide +kernel)

/-- Row (2,10), `t = 125386 + 177147z`: buyer `73956060946 + 104485552128z`. -/
def route10r125386 : Chain :=
  ⟨⟨73956060946, 104485552128⟩, 16,
    [⟨⟨62400426418, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27360239851, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11542601179, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨19478139508, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r125386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73956060946 104485552128 :=
  path (face J) hinv route10r125386 (by decide +kernel)

/-- Row (2,10), `t = 125425 + 177147z`: buyer `73979064082 + 104485552128z`. -/
def route10r125425 : Chain :=
  ⟨⟨73979064082, 104485552128⟩, 16,
    [⟨⟨62419835314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34638574123, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨962182603, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨13684374964, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r125425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 73979064082 104485552128 :=
  path (face J) hinv route10r125425 (by decide +kernel)

/-- Row (2,10), `t = 125619 + 177147z`: buyer `74093489938 + 104485552128z`. -/
def route10r125619 : Chain :=
  ⟨⟨74093489938, 104485552128⟩, 16,
    [⟨⟨58543004395, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨13009556530, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨30837467314, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨19514334763, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨27411082075, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r125619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74093489938 104485552128 :=
  path (face J) hinv route10r125619 (by decide +kernel)

/-- Row (2,10), `t = 125730 + 177147z`: buyer `74158960402 + 104485552128z`. -/
def route10r125730 : Chain :=
  ⟨⟨74158960402, 104485552128⟩, 16,
    [⟨⟨62571622834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17361402706, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨610361803, 859963392⟩, false, 17, 17⟩,
     ⟨⟨6858825931, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨54870606091, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r125730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74158960402 104485552128 :=
  path (face J) hinv route10r125730 (by decide +kernel)

/-- Row (2,10), `t = 125802 + 177147z`: buyer `74201427730 + 104485552128z`. -/
def route10r125802 : Chain :=
  ⟨⟨74201427730, 104485552128⟩, 16,
    [⟨⟨62607454642, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13725506971, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17371344763, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r125802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74201427730 104485552128 :=
  path (face J) hinv route10r125802 (by decide +kernel)

/-- Row (2,10), `t = 125865 + 177147z`: buyer `74238586642 + 104485552128z`. -/
def route10r125865 : Chain :=
  ⟨⟨74238586642, 104485552128⟩, 16,
    [⟨⟨58657648699, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨15448928050, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨54929521963, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r125865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74238586642 104485552128 :=
  path (face J) hinv route10r125865 (by decide +kernel)

/-- Row (2,10), `t = 125984 + 177147z`: buyer `74308775698 + 104485552128z`. -/
def route10r125984 : Chain :=
  ⟨⟨74308775698, 104485552128⟩, 16,
    [⟨⟨27490727611, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨39142071154, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨16513061266, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r125984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74308775698 104485552128 :=
  path (face J) hinv route10r125984 (by decide +kernel)

/-- Row (2,10), `t = 126026 + 177147z`: buyer `74333548306 + 104485552128z`. -/
def route10r126026 : Chain :=
  ⟨⟨74333548306, 104485552128⟩, 16,
    [⟨⟨66074265163, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨54999784603, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r126026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74333548306 104485552128 :=
  path (face J) hinv route10r126026 (by decide +kernel)

/-- Row (2,10), `t = 126072 + 177147z`: buyer `74360680210 + 104485552128z`. -/
def route10r126072 : Chain :=
  ⟨⟨74360680210, 104485552128⟩, 16,
    [⟨⟨62741823922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨55019859634, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20632447090, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨72617851, 102036672⟩, true, 6, 6⟩,
     ⟨⟨55019859643, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r126072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74360680210 104485552128 :=
  path (face J) hinv route10r126072 (by decide +kernel)

/-- Row (2,10), `t = 126297 + 177147z`: buyer `74493390610 + 104485552128z`. -/
def route10r126297 : Chain :=
  ⟨⟨74493390610, 104485552128⟩, 16,
    [⟨⟨62853798322, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27559026379, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r126297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74493390610 104485552128 :=
  path (face J) hinv route10r126297 (by decide +kernel)

/-- Row (2,10), `t = 126351 + 177147z`: buyer `74525241106 + 104485552128z`. -/
def route10r126351 : Chain :=
  ⟨⟨74525241106, 104485552128⟩, 16,
    [⟨⟨58884141115, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨31017160747, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6892702354, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4907011762, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨13785404779, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r126351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74525241106 104485552128 :=
  path (face J) hinv route10r126351 (by decide +kernel)

/-- Row (2,10), `t = 126352 + 177147z`: buyer `74525830930 + 104485552128z`. -/
def route10r126352 : Chain :=
  ⟨⟨74525830930, 104485552128⟩, 16,
    [⟨⟨62881169842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27571027762, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11631527380, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨46526109355, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r126352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74525830930 104485552128 :=
  path (face J) hinv route10r126352 (by decide +kernel)

/-- Row (2,10), `t = 126362 + 177147z`: buyer `74531729170 + 104485552128z`. -/
def route10r126362 : Chain :=
  ⟨⟨74531729170, 104485552128⟩, 16,
    [⟨⟨55146419668, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3446651188, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨16562606482, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r126362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74531729170 104485552128 :=
  path (face J) hinv route10r126362 (by decide +kernel)

/-- Row (2,10), `t = 126438 + 177147z`: buyer `74576555794 + 104485552128z`. -/
def route10r126438 : Chain :=
  ⟨⟨74576555794, 104485552128⟩, 16,
    [⟨⟨27589793563, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r126438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74576555794 104485552128 :=
  path (face J) hinv route10r126438 (by decide +kernel)

/-- Row (2,10), `t = 126457 + 177147z`: buyer `74587762450 + 104485552128z`. -/
def route10r126457 : Chain :=
  ⟨⟨74587762450, 104485552128⟩, 16,
    [⟨⟨55187878987, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨69847159348, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r126457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74587762450 104485552128 :=
  path (face J) hinv route10r126457 (by decide +kernel)

/-- Row (2,10), `t = 126646 + 177147z`: buyer `74699239186 + 104485552128z`. -/
def route10r126646 : Chain :=
  ⟨⟨74699239186, 104485552128⟩, 16,
    [⟨⟨63027483058, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13115915794, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨27635180491, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨41452770907, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨59021621083, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r126646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74699239186 104485552128 :=
  path (face J) hinv route10r126646 (by decide +kernel)

/-- Row (2,10), `t = 126727 + 177147z`: buyer `74747014930 + 104485552128z`. -/
def route10r126727 : Chain :=
  ⟨⟨74747014930, 104485552128⟩, 16,
    [⟨⟨31109462290, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨26248608532, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨55305710740, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r126727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74747014930 104485552128 :=
  path (face J) hinv route10r126727 (by decide +kernel)

/-- Row (2,10), `t = 126803 + 177147z`: buyer `74791841554 + 104485552128z`. -/
def route10r126803 : Chain :=
  ⟨⟨74791841554, 104485552128⟩, 16,
    [⟨⟨27669439099, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6566087602, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨864669970, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨16620409234, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r126803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74791841554 104485552128 :=
  path (face J) hinv route10r126803 (by decide +kernel)

/-- Row (2,10), `t = 126889 + 177147z`: buyer `74842566418 + 104485552128z`. -/
def route10r126889 : Chain :=
  ⟨⟨74842566418, 104485552128⟩, 16,
    [⟨⟨63148415410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27688204891, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨70085768626, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨59134867291, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r126889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74842566418 104485552128 :=
  path (face J) hinv route10r126889 (by decide +kernel)

/-- Row (2,10), `t = 126983 + 177147z`: buyer `74898009874 + 104485552128z`. -/
def route10r126983 : Chain :=
  ⟨⟨74898009874, 104485552128⟩, 16,
    [⟨⟨63195195826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13854358171, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2080500274, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨29589337234, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨16644002194, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r126983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74898009874 104485552128 :=
  path (face J) hinv route10r126983 (by decide +kernel)

/-- Row (2,10), `t = 127082 + 177147z`: buyer `74956402450 + 104485552128z`. -/
def route10r127082 : Chain :=
  ⟨⟨74956402450, 104485552128⟩, 16,
    [⟨⟨27730318834, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3290267323, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨16656978322, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r127082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 74956402450 104485552128 :=
  path (face J) hinv route10r127082 (by decide +kernel)

/-- Row (2,10), `t = 127259 + 177147z`: buyer `75060801298 + 104485552128z`. -/
def route10r127259 : Chain :=
  ⟨⟨75060801298, 104485552128⟩, 16,
    [⟨⟨66720712267, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨73301563, 102036672⟩, false, 6, 6⟩,
     ⟨⟨11715022036, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨55537882930, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r127259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75060801298 104485552128 :=
  path (face J) hinv route10r127259 (by decide +kernel)

/-- Row (2,10), `t = 127352 + 177147z`: buyer `75115654930 + 104485552128z`. -/
def route10r127352 : Chain :=
  ⟨⟨75115654930, 104485552128⟩, 16,
    [⟨⟨63378833842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27789234706, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23447166868, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨16692367762, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r127352_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75115654930 104485552128 :=
  path (face J) hinv route10r127352 (by decide +kernel)

/-- Row (2,10), `t = 127368 + 177147z`: buyer `75125092114 + 104485552128z`. -/
def route10r127368 : Chain :=
  ⟨⟨75125092114, 104485552128⟩, 16,
    [⟨⟨63386796466, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9893016244, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨55585452043, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r127368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75125092114 104485552128 :=
  path (face J) hinv route10r127368 (by decide +kernel)

/-- Row (2,10), `t = 127546 + 177147z`: buyer `75230080786 + 104485552128z`. -/
def route10r127546 : Chain :=
  ⟨⟨75230080786, 104485552128⟩, 16,
    [⟨⟨35704901620, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨19813683826, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨87071851, 120932352⟩, false, 11, 11⟩,
     ⟨⟨6957891595, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨55663133716, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r127546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75230080786 104485552128 :=
  path (face J) hinv route10r127546 (by decide +kernel)

/-- Row (2,10), `t = 127592 + 177147z`: buyer `75257212690 + 104485552128z`. -/
def route10r127592 : Chain :=
  ⟨⟨75257212690, 104485552128⟩, 16,
    [⟨⟨66895300171, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨20881203220, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7830451252, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨55683208756, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r127592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75257212690 104485552128 :=
  path (face J) hinv route10r127592 (by decide +kernel)

/-- Row (2,10), `t = 127849 + 177147z`: buyer `75408797458 + 104485552128z`. -/
def route10r127849 : Chain :=
  ⟨⟨75408797458, 104485552128⟩, 16,
    [⟨⟨52962008635, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨23538670507, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨27897683563, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r127849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75408797458 104485552128 :=
  path (face J) hinv route10r127849 (by decide +kernel)

/-- Row (2,10), `t = 128032 + 177147z`: buyer `75516735250 + 104485552128z`. -/
def route10r128032 : Chain :=
  ⟨⟨75516735250, 104485552128⟩, 16,
    [⟨⟨35840950516, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨19889181298, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4972295314, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨47144726002, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨55875230866, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r128032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75516735250 104485552128 :=
  path (face J) hinv route10r128032 (by decide +kernel)

/-- Row (2,10), `t = 128072 + 177147z`: buyer `75540328210 + 104485552128z`. -/
def route10r128072 : Chain :=
  ⟨⟨75540328210, 104485552128⟩, 16,
    [⟨⟨55892687419, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13263596722, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨16786739602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r128072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75540328210 104485552128 :=
  path (face J) hinv route10r128072 (by decide +kernel)

/-- Row (2,10), `t = 128113 + 177147z`: buyer `75564510994 + 104485552128z`. -/
def route10r128113 : Chain :=
  ⟨⟨75564510994, 104485552128⟩, 16,
    [⟨⟨63757556146, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6633921403, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨25913755, 35831808⟩, true, 14, 14⟩,
     ⟨⟨27955290196, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r128113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75564510994 104485552128 :=
  path (face J) hinv route10r128113 (by decide +kernel)

/-- Row (2,10), `t = 128135 + 177147z`: buyer `75577487122 + 104485552128z`. -/
def route10r128135 : Chain :=
  ⟨⟨75577487122, 104485552128⟩, 16,
    [⟨⟨35869783924, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨55920181492, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2211686866, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨16794997138, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r128135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75577487122 104485552128 :=
  path (face J) hinv route10r128135 (by decide +kernel)

/-- Row (2,10), `t = 128333 + 177147z`: buyer `75694272274 + 104485552128z`. -/
def route10r128333 : Chain :=
  ⟨⟨75694272274, 104485552128⟩, 16,
    [⟨⟨63867042226, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14001647860, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨276888052, 382205952⟩, false, 19, 19⟩,
     ⟨⟨16820949394, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r128333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75694272274 104485552128 :=
  path (face J) hinv route10r128333 (by decide +kernel)

/-- Row (2,10), `t = 128351 + 177147z`: buyer `75704889106 + 104485552128z`. -/
def route10r128351 : Chain :=
  ⟨⟨75704889106, 104485552128⟩, 16,
    [⟨⟨14003611723, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7001805844, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨16823308690, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r128351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75704889106 104485552128 :=
  path (face J) hinv route10r128351 (by decide +kernel)

/-- Row (2,10), `t = 128391 + 177147z`: buyer `75728482066 + 104485552128z`. -/
def route10r128391 : Chain :=
  ⟨⟨75728482066, 104485552128⟩, 16,
    [⟨⟨63895906738, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9972475003, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨7003987732, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10505981899, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨56031903451, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r128391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75728482066 104485552128 :=
  path (face J) hinv route10r128391 (by decide +kernel)

/-- Row (2,10), `t = 128535 + 177147z`: buyer `75813416722 + 104485552128z`. -/
def route10r128535 : Chain :=
  ⟨⟨75813416722, 104485552128⟩, 16,
    [⟨⟨59901958891, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨13311546418, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨233992027, 322486272⟩, true, 14, 14⟩,
     ⟨⟨14023686763, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r128535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75813416722 104485552128 :=
  path (face J) hinv route10r128535 (by decide +kernel)

/-- Row (2,10), `t = 128713 + 177147z`: buyer `75918405394 + 104485552128z`. -/
def route10r128713 : Chain :=
  ⟨⟨75918405394, 104485552128⟩, 16,
    [⟨⟨64056154546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14043107179, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨47395486738, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r128713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75918405394 104485552128 :=
  path (face J) hinv route10r128713 (by decide +kernel)

/-- Row (2,10), `t = 128723 + 177147z`: buyer `75924303634 + 104485552128z`. -/
def route10r128723 : Chain :=
  ⟨⟨75924303634, 104485552128⟩, 16,
    [⟨⟨3511049554, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨37962151858, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨468668539, 644972544⟩, false, 15, 15⟩,
     ⟨⟨28088396308, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨47399168980, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r128723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 75924303634 104485552128 :=
  path (face J) hinv route10r128723 (by decide +kernel)

/-- Row (2,10), `t = 129124 + 177147z`: buyer `76160823058 + 104485552128z`. -/
def route10r129124 : Chain :=
  ⟨⟨76160823058, 104485552128⟩, 16,
    [⟨⟨64260694450, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21131923060, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨15848942203, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨22037275, 30233088⟩, true, 9, 9⟩,
     ⟨⟨56351794834, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r129124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76160823058 104485552128 :=
  path (face J) hinv route10r129124 (by decide +kernel)

/-- Row (2,10), `t = 129514 + 177147z`: buyer `76390854418 + 104485552128z`. -/
def route10r129514 : Chain :=
  ⟨⟨76390854418, 104485552128⟩, 16,
    [⟨⟨64454783410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14130499060, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨63587245780, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨6706467316, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨71535651508, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r129514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76390854418 104485552128 :=
  path (face J) hinv route10r129514 (by decide +kernel)

/-- Row (2,10), `t = 129575 + 177147z`: buyer `76426833682 + 104485552128z`. -/
def route10r129575 : Chain :=
  ⟨⟨76426833682, 104485552128⟩, 16,
    [⟨⟨56548617499, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16983740818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r129575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76426833682 104485552128 :=
  path (face J) hinv route10r129575 (by decide +kernel)

/-- Row (2,10), `t = 129654 + 177147z`: buyer `76473429778 + 104485552128z`. -/
def route10r129654 : Chain :=
  ⟨⟨76473429778, 104485552128⟩, 16,
    [⟨⟨40282300459, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2652332491, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨31827990475, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨3536443387, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r129654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76473429778 104485552128 :=
  path (face J) hinv route10r129654 (by decide +kernel)

/-- Row (2,10), `t = 129656 + 177147z`: buyer `76474609426 + 104485552128z`. -/
def route10r129656 : Chain :=
  ⟨⟨76474609426, 104485552128⟩, 16,
    [⟨⟨64525451698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28291983508, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2983920139, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨17903520532, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨26855280820, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨16994357650, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r129656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76474609426 104485552128 :=
  path (face J) hinv route10r129656 (by decide +kernel)

/-- Row (2,10), `t = 129670 + 177147z`: buyer `76482866962 + 104485552128z`. -/
def route10r129670 : Chain :=
  ⟨⟨76482866962, 104485552128⟩, 16,
    [⟨⟨40287271483, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨30215453554, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨10610639380, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨56590076818, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r129670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76482866962 104485552128 :=
  path (face J) hinv route10r129670 (by decide +kernel)

/-- Row (2,10), `t = 129719 + 177147z`: buyer `76511768338 + 104485552128z`. -/
def route10r129719 : Chain :=
  ⟨⟨76511768338, 104485552128⟩, 16,
    [⟨⟨14152865275, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨47765920276, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨23882960116, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨17002615186, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r129719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76511768338 104485552128 :=
  path (face J) hinv route10r129719 (by decide +kernel)

/-- Row (2,10), `t = 129845 + 177147z`: buyer `76586086162 + 104485552128z`. -/
def route10r129845 : Chain :=
  ⟨⟨76586086162, 104485552128⟩, 16,
    [⟨⟨36348474484, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨56666449243, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2127391282, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨28333224667, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3361803508, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨17019130258, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r129845_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76586086162 104485552128 :=
  path (face J) hinv route10r129845 (by decide +kernel)

/-- Row (2,10), `t = 129897 + 177147z`: buyer `76616757010 + 104485552128z`. -/
def route10r129897 : Chain :=
  ⟨⟨76616757010, 104485552128⟩, 16,
    [⟨⟨40357797931, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨14172285691, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r129897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76616757010 104485552128 :=
  path (face J) hinv route10r129897 (by decide +kernel)

/-- Row (2,10), `t = 130027 + 177147z`: buyer `76693434130 + 104485552128z`. -/
def route10r130027 : Chain :=
  ⟨⟨76693434130, 104485552128⟩, 16,
    [⟨⟨64710085042, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28372938283, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨47879333362, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r130027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76693434130 104485552128 :=
  path (face J) hinv route10r130027 (by decide +kernel)

/-- Row (2,10), `t = 130254 + 177147z`: buyer `76827324178 + 104485552128z`. -/
def route10r130254 : Chain :=
  ⟨⟨76827324178, 104485552128⟩, 16,
    [⟨⟨64823054770, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28422471259, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14211235540, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨843098203, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨3372392818, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨13489571323, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r130254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76827324178 104485552128 :=
  path (face J) hinv route10r130254 (by decide +kernel)

/-- Row (2,10), `t = 130372 + 177147z`: buyer `76896923410 + 104485552128z`. -/
def route10r130372 : Chain :=
  ⟨⟨76896923410, 104485552128⟩, 16,
    [⟨⟨42672329524, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨28448218900, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27003583531, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨14224109842, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r130372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 76896923410 104485552128 :=
  path (face J) hinv route10r130372 (by decide +kernel)

/-- Row (2,10), `t = 130572 + 177147z`: buyer `77014888210 + 104485552128z`. -/
def route10r130572 : Chain :=
  ⟨⟨77014888210, 104485552128⟩, 16,
    [⟨⟨64981311922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨56983722139, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2671111954, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨32053343707, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r130572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77014888210 104485552128 :=
  path (face J) hinv route10r130572 (by decide +kernel)

/-- Row (2,10), `t = 131035 + 177147z`: buyer `77287976722 + 104485552128z`. -/
def route10r131035 : Chain :=
  ⟨⟨77287976722, 104485552128⟩, 16,
    [⟨⟨54281816299, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨38643988402, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨1908345106, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨28592890939, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨57185781778, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r131035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77287976722 104485552128 :=
  path (face J) hinv route10r131035 (by decide +kernel)

/-- Row (2,10), `t = 131122 + 177147z`: buyer `77339291410 + 104485552128z`. -/
def route10r131122 : Chain :=
  ⟨⟨77339291410, 104485552128⟩, 16,
    [⟨⟨28611874891, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22378267, 30233088⟩, false, 9, 9⟩,
     ⟨⟨20369196091, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r131122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77339291410 104485552128 :=
  path (face J) hinv route10r131122 (by decide +kernel)

/-- Row (2,10), `t = 131191 + 177147z`: buyer `77379989266 + 104485552128z`. -/
def route10r131191 : Chain :=
  ⟨⟨77379989266, 104485552128⟩, 16,
    [⟨⟨36725268340, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨20379914866, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨75566395, 102036672⟩, false, 6, 6⟩,
     ⟨⟨4528869931, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨64410595156, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨14313465586, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r131191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77379989266 104485552128 :=
  path (face J) hinv route10r131191 (by decide +kernel)

/-- Row (2,10), `t = 131322 + 177147z`: buyer `77457256210 + 104485552128z`. -/
def route10r131322 : Chain :=
  ⟨⟨77457256210, 104485552128⟩, 16,
    [⟨⟨65354559922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24178091860, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨212502763, 286654464⟩, true, 17, 17⟩,
     ⟨⟨16118727922, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨57311032564, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r131322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77457256210 104485552128 :=
  path (face J) hinv route10r131322 (by decide +kernel)

/-- Row (2,10), `t = 131394 + 177147z`: buyer `77499723538 + 104485552128z`. -/
def route10r131394 : Chain :=
  ⟨⟨77499723538, 104485552128⟩, 16,
    [⟨⟨65390391730, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22962881044, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨40822899634, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨57342454363, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r131394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77499723538 104485552128 :=
  path (face J) hinv route10r131394 (by decide +kernel)

/-- Row (2,10), `t = 131483 + 177147z`: buyer `77552217874 + 104485552128z`. -/
def route10r131483 : Chain :=
  ⟨⟨77552217874, 104485552128⟩, 16,
    [⟨⟨57381295195, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2154228274, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨48415467826, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨17233826194, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r131483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77552217874 104485552128 :=
  path (face J) hinv route10r131483 (by decide +kernel)

/-- Row (2,10), `t = 131533 + 177147z`: buyer `77581709074 + 104485552128z`. -/
def route10r131533 : Chain :=
  ⟨⟨77581709074, 104485552128⟩, 16,
    [⟨⟨36325409275, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨28701557947, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r131533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77581709074 104485552128 :=
  path (face J) hinv route10r131533 (by decide +kernel)

/-- Row (2,10), `t = 131555 + 177147z`: buyer `77594685202 + 104485552128z`. -/
def route10r131555 : Chain :=
  ⟨⟨77594685202, 104485552128⟩, 16,
    [⟨⟨43059537748, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨28706358484, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨638639380, 859963392⟩, false, 17, 17⟩,
     ⟨⟨17243263378, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r131555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77594685202 104485552128 :=
  path (face J) hinv route10r131555 (by decide +kernel)

/-- Row (2,10), `t = 131573 + 177147z`: buyer `77605302034 + 104485552128z`. -/
def route10r131573 : Chain :=
  ⟨⟨77605302034, 104485552128⟩, 16,
    [⟨⟨65479473586, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28710286219, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨40878513010, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨17245622674, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r131573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77605302034 104485552128 :=
  path (face J) hinv route10r131573 (by decide +kernel)

/-- Row (2,10), `t = 131595 + 177147z`: buyer `77618278162 + 104485552128z`. -/
def route10r131595 : Chain :=
  ⟨⟨77618278162, 104485552128⟩, 16,
    [⟨⟨45996016690, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨75799099, 102036672⟩, false, 6, 6⟩,
     ⟨⟨897346450, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨57430173556, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r131595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77618278162 104485552128 :=
  path (face J) hinv route10r131595 (by decide +kernel)

/-- Row (2,10), `t = 131628 + 177147z`: buyer `77637742354 + 104485552128z`. -/
def route10r131628 : Chain :=
  ⟨⟨77637742354, 104485552128⟩, 16,
    [⟨⟨65506845106, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28722287602, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18175822642, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨27263733940, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r131628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77637742354 104485552128 :=
  path (face J) hinv route10r131628 (by decide +kernel)

/-- Row (2,10), `t = 131701 + 177147z`: buyer `77680799506 + 104485552128z`. -/
def route10r131701 : Chain :=
  ⟨⟨77680799506, 104485552128⟩, 16,
    [⟨⟨36868035700, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨72743611051, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨57476433394, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨36371805499, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨72743611060, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r131701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77680799506 104485552128 :=
  path (face J) hinv route10r131701 (by decide +kernel)

/-- Row (2,10), `t = 131753 + 177147z`: buyer `77711470354 + 104485552128z`. -/
def route10r131753 : Chain :=
  ⟨⟨77711470354, 104485552128⟩, 16,
    [⟨⟨32343258907, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨2158651954, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨7187390866, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨189511282, 254803968⟩, false, 20, 20⟩,
     ⟨⟨17269215634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r131753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77711470354 104485552128 :=
  path (face J) hinv route10r131753 (by decide +kernel)

/-- Row (2,10), `t = 131760 + 177147z`: buyer `77715599122 + 104485552128z`. -/
def route10r131760 : Chain :=
  ⟨⟨77715599122, 104485552128⟩, 16,
    [⟨⟨54582149179, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨28751090923, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r131760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77715599122 104485552128 :=
  path (face J) hinv route10r131760 (by decide +kernel)

/-- Row (2,10), `t = 131996 + 177147z`: buyer `77854797586 + 104485552128z`. -/
def route10r131996 : Chain :=
  ⟨⟨77854797586, 104485552128⟩, 16,
    [⟨⟨7200646939, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2162633266, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨28802587762, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17301066130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r131996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77854797586 104485552128 :=
  path (face J) hinv route10r131996 (by decide +kernel)

/-- Row (2,10), `t = 132010 + 177147z`: buyer `77863055122 + 104485552128z`. -/
def route10r132010 : Chain :=
  ⟨⟨77863055122, 104485552128⟩, 16,
    [⟨⟨43208463988, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨14402821330, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r132010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77863055122 104485552128 :=
  path (face J) hinv route10r132010 (by decide +kernel)

/-- Row (2,10), `t = 132032 + 177147z`: buyer `77876031250 + 104485552128z`. -/
def route10r132032 : Chain :=
  ⟨⟨77876031250, 104485552128⟩, 16,
    [⟨⟨65707901362, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨57620886418, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17305784722, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r132032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 77876031250 104485552128 :=
  path (face J) hinv route10r132032 (by decide +kernel)

/-- Row (2,10), `t = 132244 + 177147z`: buyer `78001073938 + 104485552128z`. -/
def route10r132244 : Chain :=
  ⟨⟨78001073938, 104485552128⟩, 16,
    [⟨⟨65813406130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14428351540, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨240744052, 322486272⟩, false, 14, 14⟩,
     ⟨⟨4057973803, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨24347843227, 32614907904⟩, true, 27, 27⟩], 16⟩

theorem row10r132244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78001073938 104485552128 :=
  path (face J) hinv route10r132244 (by decide +kernel)

/-- Row (2,10), `t = 132311 + 177147z`: buyer `78040592146 + 104485552128z`. -/
def route10r132311 : Chain :=
  ⟨⟨78040592146, 104485552128⟩, 16,
    [⟨⟨37038796660, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨73080536212, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨21653492212, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7217830738, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17342353810, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r132311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78040592146 104485552128 :=
  path (face J) hinv route10r132311 (by decide +kernel)

/-- Row (2,10), `t = 132354 + 177147z`: buyer `78065954578 + 104485552128z`. -/
def route10r132354 : Chain :=
  ⟨⟨78065954578, 104485552128⟩, 16,
    [⟨⟨27414107506, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨48736191124, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨14440352923, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r132354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78065954578 104485552128 :=
  path (face J) hinv route10r132354 (by decide +kernel)

/-- Row (2,10), `t = 132423 + 177147z`: buyer `78106652434 + 104485552128z`. -/
def route10r132423 : Chain :=
  ⟨⟨78106652434, 104485552128⟩, 16,
    [⟨⟨32507732395, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4063466539, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨7223940532, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r132423_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78106652434 104485552128 :=
  path (face J) hinv route10r132423 (by decide +kernel)

/-- Row (2,10), `t = 132428 + 177147z`: buyer `78109601554 + 104485552128z`. -/
def route10r132428 : Chain :=
  ⟨⟨78109601554, 104485552128⟩, 16,
    [⟨⟨37071549172, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨14448426580, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨160719346, 214990848⟩, false, 15, 15⟩,
     ⟨⟨482158027, 644972544⟩, true, 15, 15⟩,
     ⟨⟨17357689234, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r132428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78109601554 104485552128 :=
  path (face J) hinv route10r132428 (by decide +kernel)

/-- Row (2,10), `t = 132486 + 177147z`: buyer `78143811346 + 104485552128z`. -/
def route10r132486 : Chain :=
  ⟨⟨78143811346, 104485552128⟩, 16,
    [⟨⟨10290543058, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨12196199179, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨57819018331, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r132486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78143811346 104485552128 :=
  path (face J) hinv route10r132486 (by decide +kernel)

/-- Row (2,10), `t = 132549 + 177147z`: buyer `78180970258 + 104485552128z`. -/
def route10r132549 : Chain :=
  ⟨⟨78180970258, 104485552128⟩, 16,
    [⟨⟨65965193650, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨57846512395, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨48807994843, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r132549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78180970258 104485552128 :=
  path (face J) hinv route10r132549 (by decide +kernel)

/-- Row (2,10), `t = 132713 + 177147z`: buyer `78277701394 + 104485552128z`. -/
def route10r132713 : Chain :=
  ⟨⟨78277701394, 104485552128⟩, 16,
    [⟨⟨69580179019, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨57918084283, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r132713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78277701394 104485552128 :=
  path (face J) hinv route10r132713 (by decide +kernel)

/-- Row (2,10), `t = 133173 + 177147z`: buyer `78549020434 + 104485552128z`. -/
def route10r133173 : Chain :=
  ⟨⟨78549020434, 104485552128⟩, 16,
    [⟨⟨41375615698, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨16345922194, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨18389162539, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨58118834674, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r133173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78549020434 104485552128 :=
  path (face J) hinv route10r133173 (by decide +kernel)

/-- Row (2,10), `t = 133236 + 177147z`: buyer `78586179346 + 104485552128z`. -/
def route10r133236 : Chain :=
  ⟨⟨78586179346, 104485552128⟩, 16,
    [⟨⟨62092783675, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨32707309915, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨73591447474, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨58146328747, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r133236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78586179346 104485552128 :=
  path (face J) hinv route10r133236 (by decide +kernel)

/-- Row (2,10), `t = 133247 + 177147z`: buyer `78592667410 + 104485552128z`. -/
def route10r133247 : Chain :=
  ⟨⟨78592667410, 104485552128⟩, 16,
    [⟨⟨37300816756, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨14537782324, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨255546955, 339738624⟩, false, 22, 22⟩,
     ⟨⟨21806673364, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨17465037202, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r133247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78592667410 104485552128 :=
  path (face J) hinv route10r133247 (by decide +kernel)

/-- Row (2,10), `t = 133398 + 177147z`: buyer `78681730834 + 104485552128z`. -/
def route10r133398 : Chain :=
  ⟨⟨78681730834, 104485552128⟩, 16,
    [⟨⟨62168281147, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨29108513899, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24560308603, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r133398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78681730834 104485552128 :=
  path (face J) hinv route10r133398 (by decide +kernel)

/-- Row (2,10), `t = 133506 + 177147z`: buyer `78745431826 + 104485552128z`. -/
def route10r133506 : Chain :=
  ⟨⟨78745431826, 104485552128⟩, 16,
    [⟨⟨66441458098, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58264160491, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨729124363, 967458816⟩, false, 14, 14⟩,
     ⟨⟨5462264971, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨58264160500, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r133506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78745431826 104485552128 :=
  path (face J) hinv route10r133506 (by decide +kernel)

/-- Row (2,10), `t = 133601 + 177147z`: buyer `78801465106 + 104485552128z`. -/
def route10r133601 : Chain :=
  ⟨⟨78801465106, 104485552128⟩, 16,
    [⟨⟨13836196891, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨58305619819, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r133601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78801465106 104485552128 :=
  path (face J) hinv route10r133601 (by decide +kernel)

/-- Row (2,10), `t = 133670 + 177147z`: buyer `78842162962 + 104485552128z`. -/
def route10r133670 : Chain :=
  ⟨⟨78842162962, 104485552128⟩, 16,
    [⟨⟨66523074994, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58335732370, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24610387186, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨17520480658, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r133670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78842162962 104485552128 :=
  path (face J) hinv route10r133670 (by decide +kernel)

/-- Row (2,10), `t = 133693 + 177147z`: buyer `78855728914 + 104485552128z`. -/
def route10r133693 : Chain :=
  ⟨⟨78855728914, 104485552128⟩, 16,
    [⟨⟨66534521266, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7293221236, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨43759327348, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4615241563, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨62305761115, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r133693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78855728914 104485552128 :=
  path (face J) hinv route10r133693 (by decide +kernel)

/-- Row (2,10), `t = 133982 + 177147z`: buyer `79026188050 + 104485552128z`. -/
def route10r133982 : Chain :=
  ⟨⟨79026188050, 104485552128⟩, 16,
    [⟨⟨70245500491, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨14617973332, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨21926960020, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨58471893451, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨41626963252, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r133982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79026188050 104485552128 :=
  path (face J) hinv route10r133982 (by decide +kernel)

/-- Row (2,10), `t = 133992 + 177147z`: buyer `79032086290 + 104485552128z`. -/
def route10r133992 : Chain :=
  ⟨⟨79032086290, 104485552128⟩, 16,
    [⟨⟨37004506795, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨14619064411, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r133992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79032086290 104485552128 :=
  path (face J) hinv route10r133992 (by decide +kernel)

/-- Row (2,10), `t = 134003 + 177147z`: buyer `79038574354 + 104485552128z`. -/
def route10r134003 : Chain :=
  ⟨⟨79038574354, 104485552128⟩, 16,
    [⟨⟨66688797106, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14067168139, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨58481058196, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7310132299, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17564127634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79038574354 104485552128 :=
  path (face J) hinv route10r134003 (by decide +kernel)

/-- Row (2,10), `t = 134101 + 177147z`: buyer `79096377106 + 104485552128z`. -/
def route10r134101 : Chain :=
  ⟨⟨79096377106, 104485552128⟩, 16,
    [⟨⟨66737568178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨43892870068, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨58523826763, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r134101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79096377106 104485552128 :=
  path (face J) hinv route10r134101 (by decide +kernel)

/-- Row (2,10), `t = 134138 + 177147z`: buyer `79118200594 + 104485552128z`. -/
def route10r134138 : Chain :=
  ⟨⟨79118200594, 104485552128⟩, 16,
    [⟨⟨66755981746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58539974068, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨343007659, 452984832⟩, false, 24, 24⟩,
     ⟨⟨17581822354, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79118200594 104485552128 :=
  path (face J) hinv route10r134138 (by decide +kernel)

/-- Row (2,10), `t = 134171 + 177147z`: buyer `79137664786 + 104485552128z`. -/
def route10r134171 : Chain :=
  ⟨⟨79137664786, 104485552128⟩, 16,
    [⟨⟨70344590923, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨29277187867, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r134171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79137664786 104485552128 :=
  path (face J) hinv route10r134171 (by decide +kernel)

/-- Row (2,10), `t = 134208 + 177147z`: buyer `79159488274 + 104485552128z`. -/
def route10r134208 : Chain :=
  ⟨⟨79159488274, 104485552128⟩, 16,
    [⟨⟨62545768507, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨13899059668, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨74128318228, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨43927892308, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨29285261524, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r134208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79159488274 104485552128 :=
  path (face J) hinv route10r134208 (by decide +kernel)

/-- Row (2,10), `t = 134210 + 177147z`: buyer `79160667922 + 104485552128z`. -/
def route10r134210 : Chain :=
  ⟨⟨79160667922, 104485552128⟩, 16,
    [⟨⟨66791813554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58571395867, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2198907442, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨32946410251, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨29285697844, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17591259538, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79160667922 104485552128 :=
  path (face J) hinv route10r134210 (by decide +kernel)

/-- Row (2,10), `t = 134213 + 177147z`: buyer `79162437394 + 104485552128z`. -/
def route10r134213 : Chain :=
  ⟨⟨79162437394, 104485552128⟩, 16,
    [⟨⟨58572705115, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨55598309938, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r134213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79162437394 104485552128 :=
  path (face J) hinv route10r134213 (by decide +kernel)

/-- Row (2,10), `t = 134260 + 177147z`: buyer `79190159122 + 104485552128z`. -/
def route10r134260 : Chain :=
  ⟨⟨79190159122, 104485552128⟩, 16,
    [⟨⟨29296608283, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨29296608148, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18539259931, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r134260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79190159122 104485552128 :=
  path (face J) hinv route10r134260 (by decide +kernel)

/-- Row (2,10), `t = 134273 + 177147z`: buyer `79197826834 + 104485552128z`. -/
def route10r134273 : Chain :=
  ⟨⟨79197826834, 104485552128⟩, 16,
    [⟨⟨66823166386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12360703348, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨29299444939, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27811582507, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨21974583691, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨17599517074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79197826834 104485552128 :=
  path (face J) hinv route10r134273 (by decide +kernel)

/-- Row (2,10), `t = 134368 + 177147z`: buyer `79253860114 + 104485552128z`. -/
def route10r134368 : Chain :=
  ⟨⟨79253860114, 104485552128⟩, 16,
    [⟨⟨37614625012, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨58640349268, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10995065515, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨18554173012, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r134368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79253860114 104485552128 :=
  path (face J) hinv route10r134368 (by decide +kernel)

/-- Row (2,10), `t = 134449 + 177147z`: buyer `79301635858 + 104485552128z`. -/
def route10r134449 : Chain :=
  ⟨⟨79301635858, 104485552128⟩, 16,
    [⟨⟨14668924699, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r134449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79301635858 104485552128 :=
  path (face J) hinv route10r134449 (by decide +kernel)

/-- Row (2,10), `t = 134489 + 177147z`: buyer `79325228818 + 104485552128z`. -/
def route10r134489 : Chain :=
  ⟨⟨79325228818, 104485552128⟩, 16,
    [⟨⟨66930661810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58693155346, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨41784482674, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨17627828626, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79325228818 104485552128 :=
  path (face J) hinv route10r134489 (by decide +kernel)

/-- Row (2,10), `t = 134498 + 177147z`: buyer `79330537234 + 104485552128z`. -/
def route10r134498 : Chain :=
  ⟨⟨79330537234, 104485552128⟩, 16,
    [⟨⟨37651016692, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨74288495764, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1375712884, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨24762832372, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨14674270708, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17629008274, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79330537234 104485552128 :=
  path (face J) hinv route10r134498 (by decide +kernel)

/-- Row (2,10), `t = 134538 + 177147z`: buyer `79354130194 + 104485552128z`. -/
def route10r134538 : Chain :=
  ⟨⟨79354130194, 104485552128⟩, 16,
    [⟨⟨47024669746, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨18577647307, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨58714539634, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r134538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79354130194 104485552128 :=
  path (face J) hinv route10r134538 (by decide +kernel)

/-- Row (2,10), `t = 134573 + 177147z`: buyer `79374774034 + 104485552128z`. -/
def route10r134573 : Chain :=
  ⟨⟨79374774034, 104485552128⟩, 16,
    [⟨⟨47036903131, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨6194160082, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨29364907051, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29364907060, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r134573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79374774034 104485552128 :=
  path (face J) hinv route10r134573 (by decide +kernel)

/-- Row (2,10), `t = 134628 + 177147z`: buyer `79407214354 + 104485552128z`. -/
def route10r134628 : Chain :=
  ⟨⟨79407214354, 104485552128⟩, 16,
    [⟨⟨66999837106, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨74360299483, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨29376908434, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13942556155, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r134628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79407214354 104485552128 :=
  path (face J) hinv route10r134628 (by decide +kernel)

/-- Row (2,10), `t = 134665 + 177147z`: buyer `79429037842 + 104485552128z`. -/
def route10r134665 : Chain :=
  ⟨⟨79429037842, 104485552128⟩, 16,
    [⟨⟨33058104859, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨29384981803, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4132263115, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨29384982091, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨62758745947, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r134665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79429037842 104485552128 :=
  path (face J) hinv route10r134665 (by decide +kernel)

/-- Row (2,10), `t = 134696 + 177147z`: buyer `79447322386 + 104485552128z`. -/
def route10r134696 : Chain :=
  ⟨⟨79447322386, 104485552128⟩, 16,
    [⟨⟨7347936628, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨44087613652, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨490415563, 644972544⟩, true, 15, 15⟩,
     ⟨⟨17654960530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79447322386 104485552128 :=
  path (face J) hinv route10r134696 (by decide +kernel)

/-- Row (2,10), `t = 134714 + 177147z`: buyer `79457939218 + 104485552128z`. -/
def route10r134714 : Chain :=
  ⟨⟨79457939218, 104485552128⟩, 16,
    [⟨⟨67042636210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29395674235, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6200650036, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨653974804, 859963392⟩, false, 17, 17⟩,
     ⟨⟨17657319826, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79457939218 104485552128 :=
  path (face J) hinv route10r134714 (by decide +kernel)

/-- Row (2,10), `t = 134723 + 177147z`: buyer `79463247634 + 104485552128z`. -/
def route10r134723 : Chain :=
  ⟨⟨79463247634, 104485552128⟩, 16,
    [⟨⟨67047115186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29397638098, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17658499474, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r134723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79463247634 104485552128 :=
  path (face J) hinv route10r134723 (by decide +kernel)

/-- Row (2,10), `t = 134846 + 177147z`: buyer `79535795986 + 104485552128z`. -/
def route10r134846 : Chain :=
  ⟨⟨79535795986, 104485552128⟩, 16,
    [⟨⟨70698485323, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5517089524, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨5517089650, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨29424477556, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r134846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79535795986 104485552128 :=
  path (face J) hinv route10r134846 (by decide +kernel)

/-- Row (2,10), `t = 135027 + 177147z`: buyer `79642554130 + 104485552128z`. -/
def route10r135027 : Chain :=
  ⟨⟨79642554130, 104485552128⟩, 16,
    [⟨⟨74580681691, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2330646283, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨24860227060, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨22097979604, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨29463973012, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r135027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79642554130 104485552128 :=
  path (face J) hinv route10r135027 (by decide +kernel)

/-- Row (2,10), `t = 135098 + 177147z`: buyer `79684431634 + 104485552128z`. -/
def route10r135098 : Chain :=
  ⟨⟨79684431634, 104485552128⟩, 16,
    [⟨⟨70830605899, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨14739732820, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨58958931412, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r135098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79684431634 104485552128 :=
  path (face J) hinv route10r135098 (by decide +kernel)

/-- Row (2,10), `t = 135193 + 177147z`: buyer `79740464914 + 104485552128z`. -/
def route10r135193 : Chain :=
  ⟨⟨79740464914, 104485552128⟩, 16,
    [⟨⟨74672369515, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨28002138571, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨29500195348, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨59000390731, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r135193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79740464914 104485552128 :=
  path (face J) hinv route10r135193 (by decide +kernel)

/-- Row (2,10), `t = 135349 + 177147z`: buyer `79832477458 + 104485552128z`. -/
def route10r135349 : Chain :=
  ⟨⟨79832477458, 104485552128⟩, 16,
    [⟨⟨67358652850, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29534235643, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨21025837684, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r135349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79832477458 104485552128 :=
  path (face J) hinv route10r135349 (by decide +kernel)

/-- Row (2,10), `t = 135350 + 177147z`: buyer `79833067282 + 104485552128z`. -/
def route10r135350 : Chain :=
  ⟨⟨79833067282, 104485552128⟩, 16,
    [⟨⟨70962726475, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨922951666, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨20533195, 26873856⟩, true, 12, 12⟩,
     ⟨⟨246398356, 322486272⟩, false, 14, 14⟩,
     ⟨⟨74759086324, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r135350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79833067282 104485552128 :=
  path (face J) hinv route10r135350 (by decide +kernel)

/-- Row (2,10), `t = 135398 + 177147z`: buyer `79861378834 + 104485552128z`. -/
def route10r135398 : Chain :=
  ⟨⟨79861378834, 104485552128⟩, 16,
    [⟨⟨29544927787, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1558033300, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨935875531, 1224440064⟩, false, 8, 8⟩,
     ⟨⟨7011149842, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨17746973074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r135398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79861378834 104485552128 :=
  path (face J) hinv route10r135398 (by decide +kernel)

/-- Row (2,10), `t = 135420 + 177147z`: buyer `79874354962 + 104485552128z`. -/
def route10r135420 : Chain :=
  ⟨⟨79874354962, 104485552128⟩, 16,
    [⟨⟨59099456692, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7387432084, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨246525787, 322486272⟩, true, 14, 14⟩,
     ⟨⟨59099456683, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r135420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79874354962 104485552128 :=
  path (face J) hinv route10r135420 (by decide +kernel)

/-- Row (2,10), `t = 135542 + 177147z`: buyer `79946313490 + 104485552128z`. -/
def route10r135542 : Chain :=
  ⟨⟨79946313490, 104485552128⟩, 16,
    [⟨⟨67454702002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29576349586, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3697043698, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7394087323, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨78072571, 102036672⟩, true, 6, 6⟩,
     ⟨⟨17765847442, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r135542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79946313490 104485552128 :=
  path (face J) hinv route10r135542 (by decide +kernel)

/-- Row (2,10), `t = 135578 + 177147z`: buyer `79967547154 + 104485552128z`. -/
def route10r135578 : Chain :=
  ⟨⟨79967547154, 104485552128⟩, 16,
    [⟨⟨59168410075, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17770566034, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r135578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79967547154 104485552128 :=
  path (face J) hinv route10r135578 (by decide +kernel)

/-- Row (2,10), `t = 135630 + 177147z`: buyer `79998218002 + 104485552128z`. -/
def route10r135630 : Chain :=
  ⟨⟨79998218002, 104485552128⟩, 16,
    [⟨⟨67498496434, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10534744756, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨33294995659, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨14797775899, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r135630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 79998218002 104485552128 :=
  path (face J) hinv route10r135630 (by decide +kernel)

/-- Row (2,10), `t = 135641 + 177147z`: buyer `80004706066 + 104485552128z`. -/
def route10r135641 : Chain :=
  ⟨⟨80004706066, 104485552128⟩, 16,
    [⟨⟨37970983540, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨59195904148, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨66595392532, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨7399487890, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17778823570, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r135641_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80004706066 104485552128 :=
  path (face J) hinv route10r135641 (by decide +kernel)

/-- Row (2,10), `t = 135671 + 177147z`: buyer `80022400786 + 104485552128z`. -/
def route10r135671 : Chain :=
  ⟨⟨80022400786, 104485552128⟩, 16,
    [⟨⟨29604498283, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨462570283, 603979776⟩, true, 26, 26⟩,
     ⟨⟨5550843412, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨56202289714, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r135671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80022400786 104485552128 :=
  path (face J) hinv route10r135671 (by decide +kernel)

/-- Row (2,10), `t = 135917 + 177147z`: buyer `80167497490 + 104485552128z`. -/
def route10r135917 : Chain :=
  ⟨⟨80167497490, 104485552128⟩, 16,
    [⟨⟨71259997771, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨1853636050, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨329907403, 429981696⟩, true, 16, 16⟩,
     ⟨⟨59316354388, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r135917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80167497490 104485552128 :=
  path (face J) hinv route10r135917 (by decide +kernel)

/-- Row (2,10), `t = 135926 + 177147z`: buyer `80172805906 + 104485552128z`. -/
def route10r135926 : Chain :=
  ⟨⟨80172805906, 104485552128⟩, 16,
    [⟨⟨71264716363, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨7415035156, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨29660141044, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨42230943028, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r135926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80172805906 104485552128 :=
  path (face J) hinv route10r135926 (by decide +kernel)

/-- Row (2,10), `t = 136360 + 177147z`: buyer `80428789522 + 104485552128z`. -/
def route10r136360 : Chain :=
  ⟨⟨80428789522, 104485552128⟩, 16,
    [⟨⟨67861791154, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37658473003, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨22316132107, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨23272219, 30233088⟩, true, 9, 9⟩,
     ⟨⟨14877421426, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14877421435, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r136360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80428789522 104485552128 :=
  path (face J) hinv route10r136360 (by decide +kernel)

/-- Row (2,10), `t = 136392 + 177147z`: buyer `80447663890 + 104485552128z`. -/
def route10r136392 : Chain :=
  ⟨⟨80447663890, 104485552128⟩, 16,
    [⟨⟨63563586283, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨23836344850, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨29761825483, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22321369108, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨29761825492, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r136392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80447663890 104485552128 :=
  path (face J) hinv route10r136392 (by decide +kernel)

/-- Row (2,10), `t = 136397 + 177147z`: buyer `80450613010 + 104485552128z`. -/
def route10r136397 : Chain :=
  ⟨⟨80450613010, 104485552128⟩, 16,
    [⟨⟨59525833051, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨56503037044, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨20112653323, 26121388032⟩, true, 14, 14⟩,
     ⟨⟨17877914002, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r136397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80450613010 104485552128 :=
  path (face J) hinv route10r136397 (by decide +kernel)

/-- Row (2,10), `t = 136512 + 177147z`: buyer `80518442770 + 104485552128z`. -/
def route10r136512 : Chain :=
  ⟨⟨80518442770, 104485552128⟩, 16,
    [⟨⟨67937436082, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33511511611, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨59576020651, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r136512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80518442770 104485552128 :=
  path (face J) hinv route10r136512 (by decide +kernel)

/-- Row (2,10), `t = 136542 + 177147z`: buyer `80536137490 + 104485552128z`. -/
def route10r136542 : Chain :=
  ⟨⟨80536137490, 104485552128⟩, 16,
    [⟨⟨67952366002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28281551707, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨29794556530, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨40268068786, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨50278314196, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨25139157076, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r136542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80536137490 104485552128 :=
  path (face J) hinv route10r136542 (by decide +kernel)

/-- Row (2,10), `t = 136581 + 177147z`: buyer `80559140626 + 104485552128z`. -/
def route10r136581 : Chain :=
  ⟨⟨80559140626, 104485552128⟩, 16,
    [⟨⟨59606133211, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10608611122, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨12573168724, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r136581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80559140626 104485552128 :=
  path (face J) hinv route10r136581 (by decide +kernel)

/-- Row (2,10), `t = 136665 + 177147z`: buyer `80608685842 + 104485552128z`. -/
def route10r136665 : Chain :=
  ⟨⟨80608685842, 104485552128⟩, 16,
    [⟨⟨68013578674, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18871352146, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨663445963, 859963392⟩, false, 17, 17⟩,
     ⟨⟨1572612715, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨29821395988, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r136665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80608685842 104485552128 :=
  path (face J) hinv route10r136665 (by decide +kernel)

/-- Row (2,10), `t = 136680 + 177147z`: buyer `80617533202 + 104485552128z`. -/
def route10r136680 : Chain :=
  ⟨⟨80617533202, 104485552128⟩, 16,
    [⟨⟨68021043634, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3728083636, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨22368502036, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨16776376372, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨67105505458, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r136680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80617533202 104485552128 :=
  path (face J) hinv route10r136680 (by decide +kernel)

/-- Row (2,10), `t = 136685 + 177147z`: buyer `80620482322 + 104485552128z`. -/
def route10r136685 : Chain :=
  ⟨⟨80620482322, 104485552128⟩, 16,
    [⟨⟨38263236724, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨75496455316, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨22369320082, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨29825760043, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11184659956, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨17915662738, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r136685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80620482322 104485552128 :=
  path (face J) hinv route10r136685 (by decide +kernel)

/-- Row (2,10), `t = 136811 + 177147z`: buyer `80694800146 + 104485552128z`. -/
def route10r136811 : Chain :=
  ⟨⟨80694800146, 104485552128⟩, 16,
    [⟨⟨59706508402, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17932177810, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r136811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80694800146 104485552128 :=
  path (face J) hinv route10r136811 (by decide +kernel)

/-- Row (2,10), `t = 136815 + 177147z`: buyer `80697159442 + 104485552128z`. -/
def route10r136815 : Chain :=
  ⟨⟨80697159442, 104485552128⟩, 16,
    [⟨⟨68088228274, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨75568259035, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨7463531755, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14169048571, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r136815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80697159442 104485552128 :=
  path (face J) hinv route10r136815 (by decide +kernel)

/-- Row (2,10), `t = 136877 + 177147z`: buyer `80733728530 + 104485552128z`. -/
def route10r136877 : Chain :=
  ⟨⟨80733728530, 104485552128⟩, 16,
    [⟨⟨59735311723, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨28350938962, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r136877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80733728530 104485552128 :=
  path (face J) hinv route10r136877 (by decide +kernel)

/-- Row (2,10), `t = 136944 + 177147z`: buyer `80773246738 + 104485552128z`. -/
def route10r136944 : Chain :=
  ⟨⟨80773246738, 104485552128⟩, 16,
    [⟨⟨42547224619, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨16808779954, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨5983203412, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨29882275723, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r136944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80773246738 104485552128 :=
  path (face J) hinv route10r136944 (by decide +kernel)

/-- Row (2,10), `t = 137036 + 177147z`: buyer `80827510546 + 104485552128z`. -/
def route10r137036 : Chain :=
  ⟨⟨80827510546, 104485552128⟩, 16,
    [⟨⟨29902350763, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17961669010, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r137036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80827510546 104485552128 :=
  path (face J) hinv route10r137036 (by decide +kernel)

/-- Row (2,10), `t = 137058 + 177147z`: buyer `80840486674 + 104485552128z`. -/
def route10r137058 : Chain :=
  ⟨⟨80840486674, 104485552128⟩, 16,
    [⟨⟨68209160626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7476787828, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1051423291, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨29907151147, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨59814302635, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r137058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80840486674 104485552128 :=
  path (face J) hinv route10r137058 (by decide +kernel)

/-- Row (2,10), `t = 137081 + 177147z`: buyer `80854052626 + 104485552128z`. -/
def route10r137081 : Chain :=
  ⟨⟨80854052626, 104485552128⟩, 16,
    [⟨⟨59824340155, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨17967567250, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r137081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80854052626 104485552128 :=
  path (face J) hinv route10r137081 (by decide +kernel)

/-- Row (2,10), `t = 137095 + 177147z`: buyer `80862310162 + 104485552128z`. -/
def route10r137095 : Chain :=
  ⟨⟨80862310162, 104485552128⟩, 16,
    [⟨⟨68227574194, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11218209364, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨22436418772, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨59830449931, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨63891208027, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r137095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80862310162 104485552128 :=
  path (face J) hinv route10r137095 (by decide +kernel)

/-- Row (2,10), `t = 137158 + 177147z`: buyer `80899469074 + 104485552128z`. -/
def route10r137158 : Chain :=
  ⟨⟨80899469074, 104485552128⟩, 16,
    [⟨⟨68258927026, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14964486004, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨67340187028, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r137158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80899469074 104485552128 :=
  path (face J) hinv route10r137158 (by decide +kernel)

/-- Row (2,10), `t = 137205 + 177147z`: buyer `80927190802 + 104485552128z`. -/
def route10r137205 : Chain :=
  ⟨⟨80927190802, 104485552128⟩, 16,
    [⟨⟨68282317234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨56837752651, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨59878455499, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6315305851, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r137205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80927190802 104485552128 :=
  path (face J) hinv route10r137205 (by decide +kernel)

/-- Row (2,10), `t = 137286 + 177147z`: buyer `80974966546 + 104485552128z`. -/
def route10r137286 : Chain :=
  ⟨⟨80974966546, 104485552128⟩, 16,
    [⟨⟨63980220475, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨44935353748, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨14978451250, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r137286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80974966546 104485552128 :=
  path (face J) hinv route10r137286 (by decide +kernel)

/-- Row (2,10), `t = 137308 + 177147z`: buyer `80987942674 + 104485552128z`. -/
def route10r137308 : Chain :=
  ⟨⟨80987942674, 104485552128⟩, 16,
    [⟨⟨28440210322, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨888756571, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨59923406107, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r137308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 80987942674 104485552128 :=
  path (face J) hinv route10r137308 (by decide +kernel)

/-- Row (2,10), `t = 137331 + 177147z`: buyer `81001508626 + 104485552128z`. -/
def route10r137331 : Chain :=
  ⟨⟨81001508626, 104485552128⟩, 16,
    [⟨⟨68345022898, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10666865332, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨59933443627, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r137331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81001508626 104485552128 :=
  path (face J) hinv route10r137331 (by decide +kernel)

/-- Row (2,10), `t = 137342 + 177147z`: buyer `81007996690 + 104485552128z`. -/
def route10r137342 : Chain :=
  ⟨⟨81007996690, 104485552128⟩, 16,
    [⟨⟨14984561044, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22476841588, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨40503998386, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨18001777042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r137342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81007996690 104485552128 :=
  path (face J) hinv route10r137342 (by decide +kernel)

/-- Row (2,10), `t = 137371 + 177147z`: buyer `81025101586 + 104485552128z`. -/
def route10r137371 : Chain :=
  ⟨⟨81025101586, 104485552128⟩, 16,
    [⟨⟨68364929458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨59950900171, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3161473300, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨67444762708, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r137371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81025101586 104485552128 :=
  path (face J) hinv route10r137371 (by decide +kernel)

/-- Row (2,10), `t = 137460 + 177147z`: buyer `81077595922 + 104485552128z`. -/
def route10r137460 : Chain :=
  ⟨⟨81077595922, 104485552128⟩, 16,
    [⟨⟨68409221554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨59989741012, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3163521547, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨28471693492, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r137460_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81077595922 104485552128 :=
  path (face J) hinv route10r137460 (by decide +kernel)

/-- Row (2,10), `t = 137704 + 177147z`: buyer `81221512978 + 104485552128z`. -/
def route10r137704 : Chain :=
  ⟨⟨81221512978, 104485552128⟩, 16,
    [⟨⟨68530651570, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15024056500, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨132047371, 169869312⟩, false, 21, 21⟩,
     ⟨⟨6338273851, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨67608254260, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r137704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81221512978 104485552128 :=
  path (face J) hinv route10r137704 (by decide +kernel)

/-- Row (2,10), `t = 137855 + 177147z`: buyer `81310576402 + 104485552128z`. -/
def route10r137855 : Chain :=
  ⟨⟨81310576402, 104485552128⟩, 16,
    [⟨⟨30081062251, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18069016978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r137855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81310576402 104485552128 :=
  path (face J) hinv route10r137855 (by decide +kernel)

/-- Row (2,10), `t = 137995 + 177147z`: buyer `81393151762 + 104485552128z`. -/
def route10r137995 : Chain :=
  ⟨⟨81393151762, 104485552128⟩, 16,
    [⟨⟨38629952884, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨21436879474, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15055805611, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨60223222450, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r137995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81393151762 104485552128 :=
  path (face J) hinv route10r137995 (by decide +kernel)

/-- Row (2,10), `t = 138055 + 177147z`: buyer `81428541202 + 104485552128z`. -/
def route10r138055 : Chain :=
  ⟨⟨81428541202, 104485552128⟩, 16,
    [⟨⟨57189867067, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1412095483, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨60249407284, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r138055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81428541202 104485552128 :=
  path (face J) hinv route10r138055 (by decide +kernel)

/-- Row (2,10), `t = 138173 + 177147z`: buyer `81498140434 + 104485552128z`. -/
def route10r138173 : Chain :=
  ⟨⟨81498140434, 104485552128⟩, 16,
    [⟨⟨68764055986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨60300904114, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8479814644, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨8049199060, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨28619374420, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨60300904123, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r138173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81498140434 104485552128 :=
  path (face J) hinv route10r138173 (by decide +kernel)

/-- Row (2,10), `t = 138303 + 177147z`: buyer `81574817554 + 104485552128z`. -/
def route10r138303 : Chain :=
  ⟨⟨81574817554, 104485552128⟩, 16,
    [⟨⟨68828752306, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10742362804, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨3772352404, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨30178818964, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r138303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81574817554 104485552128 :=
  path (face J) hinv route10r138303 (by decide +kernel)

/-- Row (2,10), `t = 138555 + 177147z`: buyer `81723453202 + 104485552128z`. -/
def route10r138555 : Chain :=
  ⟨⟨81723453202, 104485552128⟩, 16,
    [⟨⟨68954163634, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨60467614219, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3188721844, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨60467614228, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r138555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81723453202 104485552128 :=
  path (face J) hinv route10r138555 (by decide +kernel)

/-- Row (2,10), `t = 138571 + 177147z`: buyer `81732890386 + 104485552128z`. -/
def route10r138571 : Chain :=
  ⟨⟨81732890386, 104485552128⟩, 16,
    [⟨⟨38791196020, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨45355947634, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨30237298354, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6378180139, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨38269080820, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r138571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81732890386 104485552128 :=
  path (face J) hinv route10r138571 (by decide +kernel)

/-- Row (2,10), `t = 138584 + 177147z`: buyer `81740558098 + 104485552128z`. -/
def route10r138584 : Chain :=
  ⟨⟨81740558098, 104485552128⟩, 16,
    [⟨⟨38794835188, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨60480270226, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18164568466, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r138584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81740558098 104485552128 :=
  path (face J) hinv route10r138584 (by decide +kernel)

/-- Row (2,10), `t = 138618 + 177147z`: buyer `81760612114 + 104485552128z`. -/
def route10r138618 : Chain :=
  ⟨⟨81760612114, 104485552128⟩, 16,
    [⟨⟨68056996843, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨60495107284, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨7561888660, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15123777076, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r138618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81760612114 104485552128 :=
  path (face J) hinv route10r138618 (by decide +kernel)

/-- Row (2,10), `t = 138647 + 177147z`: buyer `81777717010 + 104485552128z`. -/
def route10r138647 : Chain :=
  ⟨⟨81777717010, 104485552128⟩, 16,
    [⟨⟨60507764308, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11345205844, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨18172826002, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r138647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81777717010 104485552128 :=
  path (face J) hinv route10r138647 (by decide +kernel)

/-- Row (2,10), `t = 138796 + 177147z`: buyer `81865600786 + 104485552128z`. -/
def route10r138796 : Chain :=
  ⟨⟨81865600786, 104485552128⟩, 16,
    [⟨⟨69074100658, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15143197492, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14374207252, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨60572789938, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨68144388724, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r138796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81865600786 104485552128 :=
  path (face J) hinv route10r138796 (by decide +kernel)

/-- Row (2,10), `t = 138874 + 177147z`: buyer `81911607058 + 104485552128z`. -/
def route10r138874 : Chain :=
  ⟨⟨81911607058, 104485552128⟩, 16,
    [⟨⟨69112918450, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨60606830251, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5681890315, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨60606830260, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r138874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81911607058 104485552128 :=
  path (face J) hinv route10r138874 (by decide +kernel)

/-- Row (2,10), `t = 138980 + 177147z`: buyer `81974128402 + 104485552128z`. -/
def route10r138980 : Chain :=
  ⟨⟨81974128402, 104485552128⟩, 16,
    [⟨⟨15163272532, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16658866, 21233664⟩, false, 18, 18⟩,
     ⟨⟨299859634, 382205952⟩, false, 19, 19⟩,
     ⟨⟨18216472978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r138980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81974128402 104485552128 :=
  path (face J) hinv route10r138980 (by decide +kernel)

/-- Row (2,10), `t = 139002 + 177147z`: buyer `81987104530 + 104485552128z`. -/
def route10r139002 : Chain :=
  ⟨⟨81987104530, 104485552128⟩, 16,
    [⟨⟨69176619442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨76776218587, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨30331345618, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34122763819, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨14395540987, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r139002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 81987104530 104485552128 :=
  path (face J) hinv route10r139002 (by decide +kernel)

/-- Row (2,10), `t = 139122 + 177147z`: buyer `82057883410 + 104485552128z`. -/
def route10r139122 : Chain :=
  ⟨⟨82057883410, 104485552128⟩, 16,
    [⟨⟨69236339122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32417929243, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨7203984274, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨30357530443, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5692036978, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨30357530452, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r139122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82057883410 104485552128 :=
  path (face J) hinv route10r139122 (by decide +kernel)

/-- Row (2,10), `t = 139176 + 177147z`: buyer `82089733906 + 104485552128z`. -/
def route10r139176 : Chain :=
  ⟨⟨82089733906, 104485552128⟩, 16,
    [⟨⟨69263212978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15184656811, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r139176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82089733906 104485552128 :=
  path (face J) hinv route10r139176 (by decide +kernel)

/-- Row (2,10), `t = 139242 + 177147z`: buyer `82128662290 + 104485552128z`. -/
def route10r139242 : Chain :=
  ⟨⟨82128662290, 104485552128⟩, 16,
    [⟨⟨38454389659, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨60767430571, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r139242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82128662290 104485552128 :=
  path (face J) hinv route10r139242 (by decide +kernel)

/-- Row (2,10), `t = 139268 + 177147z`: buyer `82143997714 + 104485552128z`. -/
def route10r139268 : Chain :=
  ⟨⟨82143997714, 104485552128⟩, 16,
    [⟨⟨69308998066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15194694331, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18254221714, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r139268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82143997714 104485552128 :=
  path (face J) hinv route10r139268 (by decide +kernel)

/-- Row (2,10), `t = 139286 + 177147z`: buyer `82154614546 + 104485552128z`. -/
def route10r139286 : Chain :=
  ⟨⟨82154614546, 104485552128⟩, 16,
    [⟨⟨38991350260, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15196658194, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨76933082251, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨73026324244, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨7598329003, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18256581010, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r139286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82154614546 104485552128 :=
  path (face J) hinv route10r139286 (by decide +kernel)

/-- Row (2,10), `t = 139420 + 177147z`: buyer `82233650962 + 104485552128z`. -/
def route10r139420 : Chain :=
  ⟨⟨82233650962, 104485552128⟩, 16,
    [⟨⟨69384642994, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨60845112235, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨80306299, 102036672⟩, false, 6, 6⟩,
     ⟨⟨11408458420, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨60845112244, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r139420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82233650962 104485552128 :=
  path (face J) hinv route10r139420 (by decide +kernel)

/-- Row (2,10), `t = 139466 + 177147z`: buyer `82260782866 + 104485552128z`. -/
def route10r139466 : Chain :=
  ⟨⟨82260782866, 104485552128⟩, 16,
    [⟨⟨60865187284, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15216296914, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22824444916, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨18280173970, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r139466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82260782866 104485552128 :=
  path (face J) hinv route10r139466 (by decide +kernel)

/-- Row (2,10), `t = 139470 + 177147z`: buyer `82263142162 + 104485552128z`. -/
def route10r139470 : Chain :=
  ⟨⟨82263142162, 104485552128⟩, 16,
    [⟨⟨69409526194, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25678237330, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨14444008498, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨3209779666, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨15216733234, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r139470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82263142162 104485552128 :=
  path (face J) hinv route10r139470 (by decide +kernel)

/-- Row (2,10), `t = 139799 + 177147z`: buyer `82457194258 + 104485552128z`. -/
def route10r139799 : Chain :=
  ⟨⟨82457194258, 104485552128⟩, 16,
    [⟨⟨15252628276, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2714640148, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨12869405074, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨18323820946, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r139799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82457194258 104485552128 :=
  path (face J) hinv route10r139799 (by decide +kernel)

/-- Row (2,10), `t = 139871 + 177147z`: buyer `82499661586 + 104485552128z`. -/
def route10r139871 : Chain :=
  ⟨⟨82499661586, 104485552128⟩, 16,
    [⟨⟨69609089458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨61041934900, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1907560459, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨18333258130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r139871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82499661586 104485552128 :=
  path (face J) hinv route10r139871 (by decide +kernel)

/-- Row (2,10), `t = 139919 + 177147z`: buyer `82527973138 + 104485552128z`. -/
def route10r139919 : Chain :=
  ⟨⟨82527973138, 104485552128⟩, 16,
    [⟨⟨48905465563, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨9660338875, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨68695743124, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨7632860347, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨38641355506, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r139919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82527973138 104485552128 :=
  path (face J) hinv route10r139919 (by decide +kernel)

/-- Row (2,10), `t = 140094 + 177147z`: buyer `82631192338 + 104485552128z`. -/
def route10r140094 : Chain :=
  ⟨⟨82631192338, 104485552128⟩, 16,
    [⟨⟨69720068530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32644421659, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨45854441371, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨3873337138, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨5731805170, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨30569627602, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r140094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82631192338 104485552128 :=
  path (face J) hinv route10r140094 (by decide +kernel)

/-- Row (2,10), `t = 140214 + 177147z`: buyer `82701971218 + 104485552128z`. -/
def route10r140214 : Chain :=
  ⟨⟨82701971218, 104485552128⟩, 16,
    [⟨⟨69779788210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38722825108, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨453783115, 573308928⟩, true, 18, 18⟩,
     ⟨⟨30595812436, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r140214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82701971218 104485552128 :=
  path (face J) hinv route10r140214 (by decide +kernel)

/-- Row (2,10), `t = 140285 + 177147z`: buyer `82743848722 + 104485552128z`. -/
def route10r140285 : Chain :=
  ⟨⟨82743848722, 104485552128⟩, 16,
    [⟨⟨61222610260, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33630580, 42467328⟩, false, 19, 19⟩,
     ⟨⟨61222603186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨510764491, 644972544⟩, true, 15, 15⟩,
     ⟨⟨18387521938, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r140285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82743848722 104485552128 :=
  path (face J) hinv route10r140285 (by decide +kernel)

/-- Row (2,10), `t = 140447 + 177147z`: buyer `82839400210 + 104485552128z`. -/
def route10r140447 : Chain :=
  ⟨⟨82839400210, 104485552128⟩, 16,
    [⟨⟨39316355956, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨30646654651, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4309685803, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨18408755602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r140447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82839400210 104485552128 :=
  path (face J) hinv route10r140447 (by decide +kernel)

/-- Row (2,10), `t = 140449 + 177147z`: buyer `82840579858 + 104485552128z`. -/
def route10r140449 : Chain :=
  ⟨⟨82840579858, 104485552128⟩, 16,
    [⟨⟨69896739250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15323545531, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15980050, 20155392⟩, false, 10, 10⟩,
     ⟨⟨22985318260, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨77575449268, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r140449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82840579858 104485552128 :=
  path (face J) hinv route10r140449 (by decide +kernel)

/-- Row (2,10), `t = 140455 + 177147z`: buyer `82844118802 + 104485552128z`. -/
def route10r140455 : Chain :=
  ⟨⟨82844118802, 104485552128⟩, 16,
    [⟨⟨69899725234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17239725172, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨61296800626, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨77578763284, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r140455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82844118802 104485552128 :=
  path (face J) hinv route10r140455 (by decide +kernel)

/-- Row (2,10), `t = 140466 + 177147z`: buyer `82850606866 + 104485552128z`. -/
def route10r140466 : Chain :=
  ⟨⟨82850606866, 104485552128⟩, 16,
    [⟨⟨69905199538, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24548327956, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨25861612978, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨61301601172, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r140466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82850606866 104485552128 :=
  path (face J) hinv route10r140466 (by decide +kernel)

/-- Row (2,10), `t = 140555 + 177147z`: buyer `82903101202 + 104485552128z`. -/
def route10r140555 : Chain :=
  ⟨⟨82903101202, 104485552128⟩, 16,
    [⟨⟨61340442004, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3234749716, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2156499883, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨18422911378, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r140555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82903101202 104485552128 :=
  path (face J) hinv route10r140555 (by decide +kernel)

/-- Row (2,10), `t = 140679 + 177147z`: buyer `82976239378 + 104485552128z`. -/
def route10r140679 : Chain :=
  ⟨⟨82976239378, 104485552128⟩, 16,
    [⟨⟨70011201970, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23022958996, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨113822002, 143327232⟩, false, 16, 16⟩,
     ⟨⟨61394557330, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r140679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 82976239378 104485552128 :=
  path (face J) hinv route10r140679 (by decide +kernel)

/-- Row (2,10), `t = 140906 + 177147z`: buyer `83110129426 + 104485552128z`. -/
def route10r140906 : Chain :=
  ⟨⟨83110129426, 104485552128⟩, 16,
    [⟨⟨70124171698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15373405819, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12971310868, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨30746811538, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18468917650, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r140906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83110129426 104485552128 :=
  path (face J) hinv route10r140906 (by decide +kernel)

/-- Row (2,10), `t = 140992 + 177147z`: buyer `83160854290 + 104485552128z`. -/
def route10r140992 : Chain :=
  ⟨⟨83160854290, 104485552128⟩, 16,
    [⟨⟨70166970802, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨51916911922, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨61531154875, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r140992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83160854290 104485552128 :=
  path (face J) hinv route10r140992 (by decide +kernel)

/-- Row (2,10), `t = 141085 + 177147z`: buyer `83215707922 + 104485552128z`. -/
def route10r141085 : Chain :=
  ⟨⟨83215707922, 104485552128⟩, 16,
    [⟨⟨30785870683, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5479223563, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨25975578322, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨21916894267, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r141085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83215707922 104485552128 :=
  path (face J) hinv route10r141085 (by decide +kernel)

/-- Row (2,10), `t = 141107 + 177147z`: buyer `83228684050 + 104485552128z`. -/
def route10r141107 : Chain :=
  ⟨⟨83228684050, 104485552128⟩, 16,
    [⟨⟨70224202162, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨43840623691, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨46186006834, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨61581342475, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨51959257714, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r141107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83228684050 104485552128 :=
  path (face J) hinv route10r141107 (by decide +kernel)

/-- Row (2,10), `t = 141189 + 177147z`: buyer `83277049618 + 104485552128z`. -/
def route10r141189 : Chain :=
  ⟨⟨83277049618, 104485552128⟩, 16,
    [⟨⟨70265010610, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨77984178139, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨69319269460, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨30808561780, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨23106422827, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨14622033403, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r141189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83277049618 104485552128 :=
  path (face J) hinv route10r141189 (by decide +kernel)

/-- Row (2,10), `t = 141266 + 177147z`: buyer `83322466066 + 104485552128z`. -/
def route10r141266 : Chain :=
  ⟨⟨83322466066, 104485552128⟩, 16,
    [⟨⟨39545623540, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨30825366139, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18516103570, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r141266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83322466066 104485552128 :=
  path (face J) hinv route10r141266 (by decide +kernel)

/-- Row (2,10), `t = 141400 + 177147z`: buyer `83401502482 + 104485552128z`. -/
def route10r141400 : Chain :=
  ⟨⟨83401502482, 104485552128⟩, 16,
    [⟨⟨39583134964, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨61709211739, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨7321942603, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨19525180276, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨8237185426, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨52067147410, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r141400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83401502482 104485552128 :=
  path (face J) hinv route10r141400 (by decide +kernel)

/-- Row (2,10), `t = 141403 + 177147z`: buyer `83403271954 + 104485552128z`. -/
def route10r141403 : Chain :=
  ⟨⟨83403271954, 104485552128⟩, 16,
    [⟨⟨61710520987, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r141403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83403271954 104485552128 :=
  path (face J) hinv route10r141403 (by decide +kernel)

/-- Row (2,10), `t = 141430 + 177147z`: buyer `83419197202 + 104485552128z`. -/
def route10r141430 : Chain :=
  ⟨⟨83419197202, 104485552128⟩, 16,
    [⟨⟨70384947634, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58587968395, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨34718796082, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨30861152146, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨34718796091, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r141430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83419197202 104485552128 :=
  path (face J) hinv route10r141430 (by decide +kernel)

/-- Row (2,10), `t = 141509 + 177147z`: buyer `83465793298 + 104485552128z`. -/
def route10r141509 : Chain :=
  ⟨⟨83465793298, 104485552128⟩, 16,
    [⟨⟨70424263090, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨61756780852, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19540231444, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨18547954066, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r141509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83465793298 104485552128 :=
  path (face J) hinv route10r141509 (by decide +kernel)

/-- Row (2,10), `t = 141558 + 177147z`: buyer `83494694674 + 104485552128z`. -/
def route10r141558 : Chain :=
  ⟨⟨83494694674, 104485552128⟩, 16,
    [⟨⟨49478337586, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨32212459, 40310784⟩, true, 11, 11⟩,
     ⟨⟨61778165140, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r141558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83494694674 104485552128 :=
  path (face J) hinv route10r141558 (by decide +kernel)

/-- Row (2,10), `t = 141576 + 177147z`: buyer `83505311506 + 104485552128z`. -/
def route10r141576 : Chain :=
  ⟨⟨83505311506, 104485552128⟩, 16,
    [⟨⟨65979505387, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨30893010292, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1930813147, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨46339515442, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r141576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83505311506 104485552128 :=
  path (face J) hinv route10r141576 (by decide +kernel)

/-- Row (2,10), `t = 141771 + 177147z`: buyer `83620327186 + 104485552128z`. -/
def route10r141771 : Chain :=
  ⟨⟨83620327186, 104485552128⟩, 16,
    [⟨⟨70554651058, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23201670484, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨46403341876, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4894102459, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨61871121298, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r141771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83620327186 104485552128 :=
  path (face J) hinv route10r141771 (by decide +kernel)

/-- Row (2,10), `t = 141824 + 177147z`: buyer `83651587858 + 104485552128z`. -/
def route10r141824 : Chain :=
  ⟨⟨83651587858, 104485552128⟩, 16,
    [⟨⟨70581027250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69631032628, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨30947125618, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18589241746, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r141824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83651587858 104485552128 :=
  path (face J) hinv route10r141824 (by decide +kernel)

/-- Row (2,10), `t = 142192 + 177147z`: buyer `83868643090 + 104485552128z`. -/
def route10r142192 : Chain :=
  ⟨⟨83868643090, 104485552128⟩, 16,
    [⟨⟨78538171483, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨16566645547, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨24267547, 30233088⟩, true, 9, 9⟩,
     ⟨⟨7756856443, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r142192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83868643090 104485552128 :=
  path (face J) hinv route10r142192 (by decide +kernel)

/-- Row (2,10), `t = 142200 + 177147z`: buyer `83873361682 + 104485552128z`. -/
def route10r142200 : Chain :=
  ⟨⟨83873361682, 104485552128⟩, 16,
    [⟨⟨70768148914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33135155227, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨34907817835, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨29453471380, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15514585714, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r142200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83873361682 104485552128 :=
  path (face J) hinv route10r142200 (by decide +kernel)

/-- Row (2,10), `t = 142317 + 177147z`: buyer `83942371090 + 104485552128z`. -/
def route10r142317 : Chain :=
  ⟨⟨83942371090, 104485552128⟩, 16,
    [⟨⟨70826375602, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23291026228, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨272941714, 339738624⟩, false, 22, 22⟩,
     ⟨⟨26202404530, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨7763675410, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r142317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83942371090 104485552128 :=
  path (face J) hinv route10r142317 (by decide +kernel)

/-- Row (2,10), `t = 142328 + 177147z`: buyer `83948859154 + 104485552128z`. -/
def route10r142328 : Chain :=
  ⟨⟨83948859154, 104485552128⟩, 16,
    [⟨⟨70831849906, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨62114203828, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2456665291, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨31057101460, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18655302034, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r142328_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 83948859154 104485552128 :=
  path (face J) hinv route10r142328 (by decide +kernel)

/-- Row (2,10), `t = 142450 + 177147z`: buyer `84020817682 + 104485552128z`. -/
def route10r142450 : Chain :=
  ⟨⟨84020817682, 104485552128⟩, 16,
    [⟨⟨39340337131, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨31083723163, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r142450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84020817682 104485552128 :=
  path (face J) hinv route10r142450 (by decide +kernel)

/-- Row (2,10), `t = 142551 + 177147z`: buyer `84080389906 + 104485552128z`. -/
def route10r142551 : Chain :=
  ⟨⟨84080389906, 104485552128⟩, 16,
    [⟨⟨66433888315, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨26245486738, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨78736460212, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨16608472075, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨14763086299, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨31105762066, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r142551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84080389906 104485552128 :=
  path (face J) hinv route10r142551 (by decide +kernel)

/-- Row (2,10), `t = 142630 + 177147z`: buyer `84126986002 + 104485552128z`. -/
def route10r142630 : Chain :=
  ⟨⟨84126986002, 104485552128⟩, 16,
    [⟨⟨70982144434, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6565007899, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨62246000827, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r142630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84126986002 104485552128 :=
  path (face J) hinv route10r142630 (by decide +kernel)

/-- Row (2,10), `t = 142676 + 177147z`: buyer `84154117906 + 104485552128z`. -/
def route10r142676 : Chain :=
  ⟨⟨84154117906, 104485552128⟩, 16,
    [⟨⟨74803660363, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨62266075867, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r142676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84154117906 104485552128 :=
  path (face J) hinv route10r142676 (by decide +kernel)

/-- Row (2,10), `t = 142846 + 177147z`: buyer `84254387986 + 104485552128z`. -/
def route10r142846 : Chain :=
  ⟨⟨84254387986, 104485552128⟩, 16,
    [⟨⟨71089639858, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46755199666, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨31170133108, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨66571368283, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r142846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84254387986 104485552128 :=
  path (face J) hinv route10r142846 (by decide +kernel)

/-- Row (2,10), `t = 142941 + 177147z`: buyer `84310421266 + 104485552128z`. -/
def route10r142941 : Chain :=
  ⟨⟨84310421266, 104485552128⟩, 16,
    [⟨⟨40014516340, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨31190862772, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨46786294162, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r142941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84310421266 104485552128 :=
  path (face J) hinv route10r142941 (by decide +kernel)

/-- Row (2,10), `t = 143136 + 177147z`: buyer `84425436946 + 104485552128z`. -/
def route10r143136 : Chain :=
  ⟨⟨84425436946, 104485552128⟩, 16,
    [⟨⟨44471012050, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨17568794827, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨694859563, 859963392⟩, false, 17, 17⟩,
     ⟨⟨8338314763, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨62466826258, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r143136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84425436946 104485552128 :=
  path (face J) hinv route10r143136 (by decide +kernel)

/-- Row (2,10), `t = 143147 + 177147z`: buyer `84431925010 + 104485552128z`. -/
def route10r143147 : Chain :=
  ⟨⟨84431925010, 104485552128⟩, 16,
    [⟨⟨71239436722, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨62471626804, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23426859988, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨33355822132, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨18762650002, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r143147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84431925010 104485552128 :=
  path (face J) hinv route10r143147 (by decide +kernel)

/-- Row (2,10), `t = 143199 + 177147z`: buyer `84462595858 + 104485552128z`. -/
def route10r143199 : Chain :=
  ⟨⟨84462595858, 104485552128⟩, 16,
    [⟨⟨66735878203, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨8788263796, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨46870740244, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨62494320331, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r143199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84462595858 104485552128 :=
  path (face J) hinv route10r143199 (by decide +kernel)

/-- Row (2,10), `t = 143363 + 177147z`: buyer `84559326994 + 104485552128z`. -/
def route10r143363 : Chain :=
  ⟨⟨84559326994, 104485552128⟩, 16,
    [⟨⟨40132649332, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15641473051, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18790961554, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r143363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84559326994 104485552128 :=
  path (face J) hinv route10r143363 (by decide +kernel)

/-- Row (2,10), `t = 143453 + 177147z`: buyer `84612411154 + 104485552128z`. -/
def route10r143453 : Chain :=
  ⟨⟨84612411154, 104485552128⟩, 16,
    [⟨⟨31302584731, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨39617333803, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨31302584722, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨62605169524, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18802758034, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r143453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84612411154 104485552128 :=
  path (face J) hinv route10r143453 (by decide +kernel)

/-- Row (2,10), `t = 143461 + 177147z`: buyer `84617129746 + 104485552128z`. -/
def route10r143461 : Chain :=
  ⟨⟨84617129746, 104485552128⟩, 16,
    [⟨⟨52826057524, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨62608661515, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨15652165195, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17608685842, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r143461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84617129746 104485552128 :=
  path (face J) hinv route10r143461 (by decide +kernel)

/-- Row (2,10), `t = 143495 + 177147z`: buyer `84637183762 + 104485552128z`. -/
def route10r143495 : Chain :=
  ⟨⟨84637183762, 104485552128⟩, 16,
    [⟨⟨75233052235, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨62623498843, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r143495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84637183762 104485552128 :=
  path (face J) hinv route10r143495 (by decide +kernel)

/-- Row (2,10), `t = 143542 + 177147z`: buyer `84664905490 + 104485552128z`. -/
def route10r143542 : Chain :=
  ⟨⟨84664905490, 104485552128⟩, 16,
    [⟨⟨71436014002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29731434571, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3915250642, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨31322005147, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r143542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84664905490 104485552128 :=
  path (face J) hinv route10r143542 (by decide +kernel)

/-- Row (2,10), `t = 143791 + 177147z`: buyer `84811771666 + 104485552128z`. -/
def route10r143791 : Chain :=
  ⟨⟨84811771666, 104485552128⟩, 16,
    [⟨⟨62752677355, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r143791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84811771666 104485552128 :=
  path (face J) hinv route10r143791 (by decide +kernel)

/-- Row (2,10), `t = 144018 + 177147z`: buyer `84945661714 + 104485552128z`. -/
def route10r144018 : Chain :=
  ⟨⟨84945661714, 104485552128⟩, 16,
    [⟨⟨29830026610, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨62851743307, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r144018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 84945661714 104485552128 :=
  path (face J) hinv route10r144018 (by decide +kernel)

/-- Row (2,10), `t = 144111 + 177147z`: buyer `85000515346 + 104485552128z`. -/
def route10r144111 : Chain :=
  ⟨⟨85000515346, 104485552128⟩, 16,
    [⟨⟨71719184818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25185337876, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨17688467764, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨15723082450, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r144111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85000515346 104485552128 :=
  path (face J) hinv route10r144111 (by decide +kernel)

/-- Row (2,10), `t = 144182 + 177147z`: buyer `85042392850 + 104485552128z`. -/
def route10r144182 : Chain :=
  ⟨⟨85042392850, 104485552128⟩, 16,
    [⟨⟨40361916916, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15730828795, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨18898309522, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r144182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85042392850 104485552128 :=
  path (face J) hinv route10r144182 (by decide +kernel)

/-- Row (2,10), `t = 144242 + 177147z`: buyer `85077782290 + 104485552128z`. -/
def route10r144242 : Chain :=
  ⟨⟨85077782290, 104485552128⟩, 16,
    [⟨⟨75624695371, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨11803031218, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨62949500020, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r144242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85077782290 104485552128 :=
  path (face J) hinv route10r144242 (by decide +kernel)

/-- Row (2,10), `t = 144564 + 177147z`: buyer `85267705618 + 104485552128z`. -/
def route10r144564 : Chain :=
  ⟨⟨85267705618, 104485552128⟩, 16,
    [⟨⟨16843003579, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨44914676212, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨63090025291, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r144564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85267705618 104485552128 :=
  path (face J) hinv route10r144564 (by decide +kernel)

/-- Row (2,10), `t = 144639 + 177147z`: buyer `85311942418 + 104485552128z`. -/
def route10r144639 : Chain :=
  ⟨⟨85311942418, 104485552128⟩, 16,
    [⟨⟨71981951410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19972434619, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨83312443, 102036672⟩, false, 6, 6⟩,
     ⟨⟨22468988692, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15780689074, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨15780689083, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r144639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85311942418 104485552128 :=
  path (face J) hinv route10r144639 (by decide +kernel)

/-- Row (2,10), `t = 144763 + 177147z`: buyer `85385080594 + 104485552128z`. -/
def route10r144763 : Chain :=
  ⟨⟨85385080594, 104485552128⟩, 16,
    [⟨⟨29984335570, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨493569307, 603979776⟩, false, 26, 26⟩,
     ⟨⟨19989557362, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨31588435828, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r144763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85385080594 104485552128 :=
  path (face J) hinv route10r144763 (by decide +kernel)

/-- Row (2,10), `t = 144821 + 177147z`: buyer `85419290386 + 104485552128z`. -/
def route10r144821 : Chain :=
  ⟨⟨85419290386, 104485552128⟩, 16,
    [⟨⟨72072526258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨31601091826, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23700818836, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨9998782939, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨18982064530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r144821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85419290386 104485552128 :=
  path (face J) hinv route10r144821 (by decide +kernel)

/-- Row (2,10), `t = 144834 + 177147z`: buyer `85426958098 + 104485552128z`. -/
def route10r144834 : Chain :=
  ⟨⟨85426958098, 104485552128⟩, 16,
    [⟨⟨63207857044, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1975245490, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨15801964075, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨83424763, 102036672⟩, true, 6, 6⟩,
     ⟨⟨14999520763, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r144834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85426958098 104485552128 :=
  path (face J) hinv route10r144834 (by decide +kernel)

/-- Row (2,10), `t = 144871 + 177147z`: buyer `85448781586 + 104485552128z`. -/
def route10r144871 : Chain :=
  ⟨⟨85448781586, 104485552128⟩, 16,
    [⟨⟨72097409458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15003352594, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨63224004340, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨67515086683, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r144871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85448781586 104485552128 :=
  path (face J) hinv route10r144871 (by decide +kernel)

/-- Row (2,10), `t = 144947 + 177147z`: buyer `85493608210 + 104485552128z`. -/
def route10r144947 : Chain :=
  ⟨⟨85493608210, 104485552128⟩, 16,
    [⟨⟨31628585908, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17791079572, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨18998579602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r144947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85493608210 104485552128 :=
  path (face J) hinv route10r144947 (by decide +kernel)

/-- Row (2,10), `t = 144952 + 177147z`: buyer `85496557330 + 104485552128z`. -/
def route10r144952 : Chain :=
  ⟨⟨85496557330, 104485552128⟩, 16,
    [⟨⟨53375079835, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨63259353883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨67552835419, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r144952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85496557330 104485552128 :=
  path (face J) hinv route10r144952 (by decide +kernel)

/-- Row (2,10), `t = 145136 + 177147z`: buyer `85605084946 + 104485552128z`. -/
def route10r145136 : Chain :=
  ⟨⟨85605084946, 104485552128⟩, 16,
    [⟨⟨63339654034, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨208761067, 254803968⟩, true, 20, 20⟩,
     ⟨⟨17814277810, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨17814277396, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨19023352210, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r145136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85605084946 104485552128 :=
  path (face J) hinv route10r145136 (by decide +kernel)

/-- Row (2,10), `t = 145272 + 177147z`: buyer `85685301010 + 104485552128z`. -/
def route10r145272 : Chain :=
  ⟨⟨85685301010, 104485552128⟩, 16,
    [⟨⟨33850983115, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨10029920923, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨31699503163, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r145272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85685301010 104485552128 :=
  path (face J) hinv route10r145272 (by decide +kernel)

/-- Row (2,10), `t = 145459 + 177147z`: buyer `85795598098 + 104485552128z`. -/
def route10r145459 : Chain :=
  ⟨⟨85795598098, 104485552128⟩, 16,
    [⟨⟨72390035890, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨31740307858, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨743913460, 905969664⟩, false, 25, 25⟩,
     ⟨⟨22596371515, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r145459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85795598098 104485552128 :=
  path (face J) hinv route10r145459 (by decide +kernel)

/-- Row (2,10), `t = 145547 + 177147z`: buyer `85847502610 + 104485552128z`. -/
def route10r145547 : Chain :=
  ⟨⟨85847502610, 104485552128⟩, 16,
    [⟨⟨76308891211, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨15073361227, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨63519020146, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r145547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85847502610 104485552128 :=
  path (face J) hinv route10r145547 (by decide +kernel)

/-- Row (2,10), `t = 145636 + 177147z`: buyer `85899996946 + 104485552128z`. -/
def route10r145636 : Chain :=
  ⟨⟨85899996946, 104485552128⟩, 16,
    [⟨⟨72478122418, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15889465243, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33935801266, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨53626945204, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r145636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85899996946 104485552128 :=
  path (face J) hinv route10r145636 (by decide +kernel)

/-- Row (2,10), `t = 145656 + 177147z`: buyer `85911793426 + 104485552128z`. -/
def route10r145656 : Chain :=
  ⟨⟨85911793426, 104485552128⟩, 16,
    [⟨⟨72488075698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17878103227, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨47674941940, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨63566589259, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r145656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85911793426 104485552128 :=
  path (face J) hinv route10r145656 (by decide +kernel)

/-- Row (2,10), `t = 145791 + 177147z`: buyer `85991419666 + 104485552128z`. -/
def route10r145791 : Chain :=
  ⟨⟨85991419666, 104485552128⟩, 16,
    [⟨⟨67943837755, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨63625505131, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r145791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 85991419666 104485552128 :=
  path (face J) hinv route10r145791 (by decide +kernel)

/-- Row (2,10), `t = 145811 + 177147z`: buyer `86003216146 + 104485552128z`. -/
def route10r145811 : Chain :=
  ⟨⟨86003216146, 104485552128⟩, 16,
    [⟨⟨72565213618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨63634233403, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2388978226, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨67953158578, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨76447303444, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3977139547, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨19111825810, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r145811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86003216146 104485552128 :=
  path (face J) hinv route10r145811 (by decide +kernel)

/-- Row (2,10), `t = 145953 + 177147z`: buyer `86086971154 + 104485552128z`. -/
def route10r145953 : Chain :=
  ⟨⟨86086971154, 104485552128⟩, 16,
    [⟨⟨72635881906, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨60461631307, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨13435918075, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨31848102091, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r145953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86086971154 104485552128 :=
  path (face J) hinv route10r145953 (by decide +kernel)

/-- Row (2,10), `t = 146090 + 177147z`: buyer `86167777042 + 104485552128z`. -/
def route10r146090 : Chain :=
  ⟨⟨86167777042, 104485552128⟩, 16,
    [⟨⟨40896034804, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨63755992882, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2988562132, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨84148219, 102036672⟩, true, 6, 6⟩,
     ⟨⟨19148394898, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r146090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86167777042 104485552128 :=
  path (face J) hinv route10r146090 (by decide +kernel)

/-- Row (2,10), `t = 146091 + 177147z`: buyer `86168366866 + 104485552128z`. -/
def route10r146091 : Chain :=
  ⟨⟨86168366866, 104485552128⟩, 16,
    [⟨⟨72704559538, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨30259399060, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨157601035, 191102976⟩, true, 18, 18⟩,
     ⟨⟨71725982932, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨31878214651, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r146091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86168366866 104485552128 :=
  path (face J) hinv route10r146091 (by decide +kernel)

/-- Row (2,10), `t = 146107 + 177147z`: buyer `86177804050 + 104485552128z`. -/
def route10r146107 : Chain :=
  ⟨⟨86177804050, 104485552128⟩, 16,
    [⟨⟨71733838411, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨30262713076, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨31881705940, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨63763411924, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r146107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86177804050 104485552128 :=
  path (face J) hinv route10r146107 (by decide +kernel)

/-- Row (2,10), `t = 146128 + 177147z`: buyer `86190190354 + 104485552128z`. -/
def route10r146128 : Chain :=
  ⟨⟨86190190354, 104485552128⟩, 16,
    [⟨⟨80712167275, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13452027796, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨31886288308, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r146128_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86190190354 104485552128 :=
  path (face J) hinv route10r146128 (by decide +kernel)

/-- Row (2,10), `t = 146202 + 177147z`: buyer `86233837330 + 104485552128z`. -/
def route10r146202 : Chain :=
  ⟨⟨86233837330, 104485552128⟩, 16,
    [⟨⟨51101533234, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨8972560018, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨63804871243, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r146202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86233837330 104485552128 :=
  path (face J) hinv route10r146202 (by decide +kernel)

/-- Row (2,10), `t = 146274 + 177147z`: buyer `86276304658 + 104485552128z`. -/
def route10r146274 : Chain :=
  ⟨⟨86276304658, 104485552128⟩, 16,
    [⟨⟨72795632050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨40396404187, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨15959073259, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r146274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86276304658 104485552128 :=
  path (face J) hinv route10r146274 (by decide +kernel)

/-- Row (2,10), `t = 146366 + 177147z`: buyer `86330568466 + 104485552128z`. -/
def route10r146366 : Chain :=
  ⟨⟨86330568466, 104485552128⟩, 16,
    [⟨⟨76738283083, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨10105452946, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨31938221611, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨63876443122, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r146366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86330568466 104485552128 :=
  path (face J) hinv route10r146366 (by decide +kernel)

/-- Row (2,10), `t = 146380 + 177147z`: buyer `86338826002 + 104485552128z`. -/
def route10r146380 : Chain :=
  ⟨⟨86338826002, 104485552128⟩, 16,
    [⟨⟨72848384434, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨63882552907, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29608651, 35831808⟩, true, 14, 14⟩,
     ⟨⟨63882552916, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r146380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86338826002 104485552128 :=
  path (face J) hinv route10r146380 (by decide +kernel)

/-- Row (2,10), `t = 146560 + 177147z`: buyer `86444994322 + 104485552128z`. -/
def route10r146560 : Chain :=
  ⟨⟨86444994322, 104485552128⟩, 16,
    [⟨⟨7995138427, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5059423531, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨7589135611, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨15990277492, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨71956245844, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r146560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86444994322 104485552128 :=
  path (face J) hinv route10r146560 (by decide +kernel)

/-- Row (2,10), `t = 146653 + 177147z`: buyer `86499847954 + 104485552128z`. -/
def route10r146653 : Chain :=
  ⟨⟨86499847954, 104485552128⟩, 16,
    [⟨⟨72001905643, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16000423435, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1601849035, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨48001270420, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨68345558875, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r146653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86499847954 104485552128 :=
  path (face J) hinv route10r146653 (by decide +kernel)

/-- Row (2,10), `t = 146763 + 177147z`: buyer `86564728594 + 104485552128z`. -/
def route10r146763 : Chain :=
  ⟨⟨86564728594, 104485552128⟩, 16,
    [⟨⟨68396822587, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨32024849716, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨54041933899, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r146763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86564728594 104485552128 :=
  path (face J) hinv route10r146763 (by decide +kernel)

/-- Row (2,10), `t = 146824 + 177147z`: buyer `86600707858 + 104485552128z`. -/
def route10r146824 : Chain :=
  ⟨⟨86600707858, 104485552128⟩, 16,
    [⟨⟨40548296683, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨16019080084, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32038160338, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r146824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86600707858 104485552128 :=
  path (face J) hinv route10r146824 (by decide +kernel)

/-- Row (2,10), `t = 146861 + 177147z`: buyer `86622531346 + 104485552128z`. -/
def route10r146861 : Chain :=
  ⟨⟨86622531346, 104485552128⟩, 16,
    [⟨⟨76997805643, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨32046233995, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨751083643, 905969664⟩, false, 25, 25⟩,
     ⟨⟨32046234004, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨45628329268, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r146861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86622531346 104485552128 :=
  path (face J) hinv route10r146861 (by decide +kernel)

/-- Row (2,10), `t = 146999 + 177147z`: buyer `86703927058 + 104485552128z`. -/
def route10r146999 : Chain :=
  ⟨⟨86703927058, 104485552128⟩, 16,
    [⟨⟨32076346555, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19267539346, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r146999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86703927058 104485552128 :=
  path (face J) hinv route10r146999 (by decide +kernel)

/-- Row (2,10), `t = 147044 + 177147z`: buyer `86730469138 + 104485552128z`. -/
def route10r147044 : Chain :=
  ⟨⟨86730469138, 104485552128⟩, 16,
    [⟨⟨64172331739, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨19273437586, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r147044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86730469138 104485552128 :=
  path (face J) hinv route10r147044 (by decide +kernel)

/-- Row (2,10), `t = 147125 + 177147z`: buyer `86778244882 + 104485552128z`. -/
def route10r147125 : Chain :=
  ⟨⟨86778244882, 104485552128⟩, 16,
    [⟨⟨73219144114, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32103840628, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6019470100, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨19284054418, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r147125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86778244882 104485552128 :=
  path (face J) hinv route10r147125 (by decide +kernel)

/-- Row (2,10), `t = 147195 + 177147z`: buyer `86819532562 + 104485552128z`. -/
def route10r147195 : Chain :=
  ⟨⟨86819532562, 104485552128⟩, 16,
    [⟨⟨72268009012, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨752791771, 905969664⟩, true, 25, 25⟩,
     ⟨⟨32119115122, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8029778779, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r147195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86819532562 104485552128 :=
  path (face J) hinv route10r147195 (by decide +kernel)

/-- Row (2,10), `t = 147294 + 177147z`: buyer `86877925138 + 104485552128z`. -/
def route10r147294 : Chain :=
  ⟨⟨86877925138, 104485552128⟩, 16,
    [⟨⟨73303249330, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11440714420, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨64281435211, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r147294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86877925138 104485552128 :=
  path (face J) hinv route10r147294 (by decide +kernel)

/-- Row (2,10), `t = 147472 + 177147z`: buyer `86982913810 + 104485552128z`. -/
def route10r147472 : Chain :=
  ⟨⟨86982913810, 104485552128⟩, 16,
    [⟨⟨41282906356, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨22909080178, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨84944251, 102036672⟩, false, 6, 6⟩,
     ⟨⟨27151502194, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨64359116884, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r147472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 86982913810 104485552128 :=
  path (face J) hinv route10r147472 (by decide +kernel)

/-- Row (2,10), `t = 147818 + 177147z`: buyer `87186992914 + 104485552128z`. -/
def route10r147818 : Chain :=
  ⟨⟨87186992914, 104485552128⟩, 16,
    [⟨⟨32255058043, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19374887314, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r147818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87186992914 104485552128 :=
  path (face J) hinv route10r147818 (by decide +kernel)

/-- Row (2,10), `t = 147870 + 177147z`: buyer `87217663762 + 104485552128z`. -/
def route10r147870 : Chain :=
  ⟨⟨87217663762, 104485552128⟩, 16,
    [⟨⟨73589903794, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34456360987, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨7656969106, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨18149852692, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨32266404955, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨24199803604, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r147870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87217663762 104485552128 :=
  path (face J) hinv route10r147870 (by decide +kernel)

/-- Row (2,10), `t = 147889 + 177147z`: buyer `87228870418 + 104485552128z`. -/
def route10r147889 : Chain :=
  ⟨⟨87228870418, 104485552128⟩, 16,
    [⟨⟨8067637684, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨25239835, 30233088⟩, false, 9, 9⟩,
     ⟨⟨22973858875, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r147889_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87228870418 104485552128 :=
  path (face J) hinv route10r147889 (by decide +kernel)

/-- Row (2,10), `t = 147894 + 177147z`: buyer `87231819538 + 104485552128z`. -/
def route10r147894 : Chain :=
  ⟨⟨87231819538, 104485552128⟩, 16,
    [⟨⟨68923906795, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨16135820884, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32271641812, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨15316423732, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r147894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87231819538 104485552128 :=
  path (face J) hinv route10r147894 (by decide +kernel)

/-- Row (2,10), `t = 148039 + 177147z`: buyer `87317344018 + 104485552128z`. -/
def route10r148039 : Chain :=
  ⟨⟨87317344018, 104485552128⟩, 16,
    [⟨⟨32303281780, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨48454922674, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨12113730667, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r148039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87317344018 104485552128 :=
  path (face J) hinv route10r148039 (by decide +kernel)

/-- Row (2,10), `t = 148064 + 177147z`: buyer `87332089618 + 104485552128z`. -/
def route10r148064 : Chain :=
  ⟨⟨87332089618, 104485552128⟩, 16,
    [⟨⟨73686450610, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨64617473899, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨61336117810, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r148064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87332089618 104485552128 :=
  path (face J) hinv route10r148064 (by decide +kernel)

/-- Row (2,10), `t = 148088 + 177147z`: buyer `87346245394 + 104485552128z`. -/
def route10r148088 : Chain :=
  ⟨⟨87346245394, 104485552128⟩, 16,
    [⟨⟨73698394546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32313973915, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2426284594, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨8626789675, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨34507158706, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨19410276754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r148088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87346245394 104485552128 :=
  path (face J) hinv route10r148088 (by decide +kernel)

/-- Row (2,10), `t = 148111 + 177147z`: buyer `87359811346 + 104485552128z`. -/
def route10r148111 : Chain :=
  ⟨⟨87359811346, 104485552128⟩, 16,
    [⟨⟨73709840818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9089716690, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨16159496338, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨72717733531, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨69025036123, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r148111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87359811346 104485552128 :=
  path (face J) hinv route10r148111 (by decide +kernel)

/-- Row (2,10), `t = 148137 + 177147z`: buyer `87375146770 + 104485552128z`. -/
def route10r148137 : Chain :=
  ⟨⟨87375146770, 104485552128⟩, 16,
    [⟨⟨69037153003, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨24243499540, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨16162333003, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32324666059, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r148137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87375146770 104485552128 :=
  path (face J) hinv route10r148137 (by decide +kernel)

/-- Row (2,10), `t = 148188 + 177147z`: buyer `87405227794 + 104485552128z`. -/
def route10r148188 : Chain :=
  ⟨⟨87405227794, 104485552128⟩, 16,
    [⟨⟨34530460363, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨4041974260, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨16167897307, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨27283326706, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r148188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87405227794 104485552128 :=
  path (face J) hinv route10r148188 (by decide +kernel)

/-- Row (2,10), `t = 148196 + 177147z`: buyer `87409946386 + 104485552128z`. -/
def route10r148196 : Chain :=
  ⟨⟨87409946386, 104485552128⟩, 16,
    [⟨⟨73752142258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨64675080532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16168770226, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨10231799860, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨43704973234, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨19424432530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r148196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87409946386 104485552128 :=
  path (face J) hinv route10r148196 (by decide +kernel)

/-- Row (2,10), `t = 148228 + 177147z`: buyer `87428820754 + 104485552128z`. -/
def route10r148228 : Chain :=
  ⟨⟨87428820754, 104485552128⟩, 16,
    [⟨⟨64689045787, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨34539781042, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨23026520692, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r148228_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87428820754 104485552128 :=
  path (face J) hinv route10r148228 (by decide +kernel)

/-- Row (2,10), `t = 148277 + 177147z`: buyer `87457722130 + 104485552128z`. -/
def route10r148277 : Chain :=
  ⟨⟨87457722130, 104485552128⟩, 16,
    [⟨⟨16177607515, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨19435049362, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r148277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87457722130 104485552128 :=
  path (face J) hinv route10r148277 (by decide +kernel)

/-- Row (2,10), `t = 148327 + 177147z`: buyer `87487213330 + 104485552128z`. -/
def route10r148327 : Chain :=
  ⟨⟨87487213330, 104485552128⟩, 16,
    [⟨⟨41522251636, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨34562849707, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨24274594027, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨32366125387, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨81926754868, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r148327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87487213330 104485552128 :=
  path (face J) hinv route10r148327 (by decide +kernel)

/-- Row (2,10), `t = 148518 + 177147z`: buyer `87599869714 + 104485552128z`. -/
def route10r148518 : Chain :=
  ⟨⟨87599869714, 104485552128⟩, 16,
    [⟨⟨73912390066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨64815605803, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨46143141076, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨12152926036, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨64815605812, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r148518_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87599869714 104485552128 :=
  path (face J) hinv route10r148518 (by decide +kernel)

/-- Row (2,10), `t = 148610 + 177147z`: buyer `87654133522 + 104485552128z`. -/
def route10r148610 : Chain :=
  ⟨⟨87654133522, 104485552128⟩, 16,
    [⟨⟨64855755892, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨541074898, 644972544⟩, false, 15, 15⟩,
     ⟨⟨12160454194, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨19478696338, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r148610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87654133522 104485552128 :=
  path (face J) hinv route10r148610 (by decide +kernel)

/-- Row (2,10), `t = 148671 + 177147z`: buyer `87690112786 + 104485552128z`. -/
def route10r148671 : Chain :=
  ⟨⟨87690112786, 104485552128⟩, 16,
    [⟨⟨73988532658, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32441188564, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1283074354, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨36496337140, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r148671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87690112786 104485552128 :=
  path (face J) hinv route10r148671 (by decide +kernel)

/-- Row (2,10), `t = 148759 + 177147z`: buyer `87742017298 + 104485552128z`. -/
def route10r148759 : Chain :=
  ⟨⟨87742017298, 104485552128⟩, 16,
    [⟨⟨74032327090, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨48690586162, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨16230195316, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨82165364146, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨69327026011, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r148759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87742017298 104485552128 :=
  path (face J) hinv route10r148759 (by decide +kernel)

/-- Row (2,10), `t = 148907 + 177147z`: buyer `87829311250 + 104485552128z`. -/
def route10r148907 : Chain :=
  ⟨⟨87829311250, 104485552128⟩, 16,
    [⟨⟨74105981362, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32492685403, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27415703314, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨19517624722, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r148907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87829311250 104485552128 :=
  path (face J) hinv route10r148907 (by decide +kernel)

/-- Row (2,10), `t = 149011 + 177147z`: buyer `87890652946 + 104485552128z`. -/
def route10r149011 : Chain :=
  ⟨⟨87890652946, 104485552128⟩, 16,
    [⟨⟨41152276459, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨406901170, 483729408⟩, true, 13, 13⟩,
     ⟨⟨10288069138, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨32515378930, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r149011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87890652946 104485552128 :=
  path (face J) hinv route10r149011 (by decide +kernel)

/-- Row (2,10), `t = 149064 + 177147z`: buyer `87921913618 + 104485552128z`. -/
def route10r149064 : Chain :=
  ⟨⟨87921913618, 104485552128⟩, 16,
    [⟨⟨52101874738, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨32526943444, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨65053887796, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r149064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87921913618 104485552128 :=
  path (face J) hinv route10r149064 (by decide +kernel)

/-- Row (2,10), `t = 149114 + 177147z`: buyer `87951404818 + 104485552128z`. -/
def route10r149114 : Chain :=
  ⟨⟨87951404818, 104485552128⟩, 16,
    [⟨⟨9151271506, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨16268927122, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨24403390642, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨19544756626, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r149114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87951404818 104485552128 :=
  path (face J) hinv route10r149114 (by decide +kernel)

/-- Row (2,10), `t = 149182 + 177147z`: buyer `87991512850 + 104485552128z`. -/
def route10r149182 : Chain :=
  ⟨⟨87991512850, 104485552128⟩, 16,
    [⟨⟨65105384635, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r149182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 87991512850 104485552128 :=
  path (face J) hinv route10r149182 (by decide +kernel)

/-- Row (2,10), `t = 149582 + 177147z`: buyer `88227442450 + 104485552128z`. -/
def route10r149582 : Chain :=
  ⟨⟨88227442450, 104485552128⟩, 16,
    [⟨⟨74441904562, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32639975092, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4589996491, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨2294998219, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨19606098322, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r149582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88227442450 104485552128 :=
  path (face J) hinv route10r149582 (by decide +kernel)

/-- Row (2,10), `t = 149775 + 177147z`: buyer `88341278482 + 104485552128z`. -/
def route10r149775 : Chain :=
  ⟨⟨88341278482, 104485552128⟩, 16,
    [⟨⟨74537953714, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11633419387, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨430867378, 509607936⟩, true, 21, 21⟩,
     ⟨⟨32682089035, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r149775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88341278482 104485552128 :=
  path (face J) hinv route10r149775 (by decide +kernel)

/-- Row (2,10), `t = 149915 + 177147z`: buyer `88423853842 + 104485552128z`. -/
def route10r149915 : Chain :=
  ⟨⟨88423853842, 104485552128⟩, 16,
    [⟨⟨16356319003, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2456218162, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨16356318994, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨20700966187, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨19649745298, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r149915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88423853842 104485552128 :=
  path (face J) hinv route10r149915 (by decide +kernel)

/-- Row (2,10), `t = 150156 + 177147z`: buyer `88566001426 + 104485552128z`. -/
def route10r150156 : Chain :=
  ⟨⟨88566001426, 104485552128⟩, 16,
    [⟨⟨74727563698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨65530451755, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨121489714, 143327232⟩, true, 16, 16⟩,
     ⟨⟨65530451764, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r150156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88566001426 104485552128 :=
  path (face J) hinv route10r150156 (by decide +kernel)

/-- Row (2,10), `t = 150251 + 177147z`: buyer `88622034706 + 104485552128z`. -/
def route10r150251 : Chain :=
  ⟨⟨88622034706, 104485552128⟩, 16,
    [⟨⟨42060848500, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨26258380651, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨8196488884, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨32785955371, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨62242087474, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r150251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88622034706 104485552128 :=
  path (face J) hinv route10r150251 (by decide +kernel)

/-- Row (2,10), `t = 150383 + 177147z`: buyer `88699891474 + 104485552128z`. -/
def route10r150383 : Chain :=
  ⟨⟨88699891474, 104485552128⟩, 16,
    [⟨⟨74840533426, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨65629517707, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2463885874, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨10382794795, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨19711086994, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r150383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88699891474 104485552128 :=
  path (face J) hinv route10r150383 (by decide +kernel)

/-- Row (2,10), `t = 150401 + 177147z`: buyer `88710508306 + 104485552128z`. -/
def route10r150401 : Chain :=
  ⟨⟨88710508306, 104485552128⟩, 16,
    [⟨⟨74849491378, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32818686580, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27690766804, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨19713446290, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r150401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88710508306 104485552128 :=
  path (face J) hinv route10r150401 (by decide +kernel)

/-- Row (2,10), `t = 150429 + 177147z`: buyer `88727023378 + 104485552128z`. -/
def route10r150429 : Chain :=
  ⟨⟨88727023378, 104485552128⟩, 16,
    [⟨⟨74863425970, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26289488404, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨973684756, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨8206199092, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨65649592756, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r150429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88727023378 104485552128 :=
  path (face J) hinv route10r150429 (by decide +kernel)

/-- Row (2,10), `t = 150554 + 177147z`: buyer `88800751378 + 104485552128z`. -/
def route10r150554 : Chain :=
  ⟨⟨88800751378, 104485552128⟩, 16,
    [⟨⟨74925633970, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32852072242, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13859468020, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨19733500306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r150554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88800751378 104485552128 :=
  path (face J) hinv route10r150554 (by decide +kernel)

/-- Row (2,10), `t = 150600 + 177147z`: buyer `88827883282 + 104485552128z`. -/
def route10r150600 : Chain :=
  ⟨⟨88827883282, 104485552128⟩, 16,
    [⟨⟨74948526514, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨46789996123, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨16431054868, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨24646582324, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r150600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88827883282 104485552128 :=
  path (face J) hinv route10r150600 (by decide +kernel)

/-- Row (2,10), `t = 150640 + 177147z`: buyer `88851476242 + 104485552128z`. -/
def route10r150640 : Chain :=
  ⟨⟨88851476242, 104485552128⟩, 16,
    [⟨⟨32870838043, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r150640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88851476242 104485552128 :=
  path (face J) hinv route10r150640 (by decide +kernel)

/-- Row (2,10), `t = 150685 + 177147z`: buyer `88878018322 + 104485552128z`. -/
def route10r150685 : Chain :=
  ⟨⟨88878018322, 104485552128⟩, 16,
    [⟨⟨42182340724, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨65761314706, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2055041083, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨27743054644, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r150685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88878018322 104485552128 :=
  path (face J) hinv route10r150685 (by decide +kernel)

/-- Row (2,10), `t = 150734 + 177147z`: buyer `88906919698 + 104485552128z`. -/
def route10r150734 : Chain :=
  ⟨⟨88906919698, 104485552128⟩, 16,
    [⟨⟨16445674747, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨19757093266, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r150734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88906919698 104485552128 :=
  path (face J) hinv route10r150734 (by decide +kernel)

/-- Row (2,10), `t = 150774 + 177147z`: buyer `88930512658 + 104485552128z`. -/
def route10r150774 : Chain :=
  ⟨⟨88930512658, 104485552128⟩, 16,
    [⟨⟨83278321867, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨20819580436, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨65800155547, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r150774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88930512658 104485552128 :=
  path (face J) hinv route10r150774 (by decide +kernel)

/-- Row (2,10), `t = 150867 + 177147z`: buyer `88985366290 + 104485552128z`. -/
def route10r150867 : Chain :=
  ⟨⟨88985366290, 104485552128⟩, 16,
    [⟨⟨62497266859, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨4629427147, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨65840742100, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨32920371019, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r150867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 88985366290 104485552128 :=
  path (face J) hinv route10r150867 (by decide +kernel)

/-- Row (2,10), `t = 150955 + 177147z`: buyer `89037270802 + 104485552128z`. -/
def route10r150955 : Chain :=
  ⟨⟨89037270802, 104485552128⟩, 16,
    [⟨⟨75125197234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨83378294731, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨412209586, 483729408⟩, false, 13, 13⟩,
     ⟨⟨65879146459, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r150955_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89037270802 104485552128 :=
  path (face J) hinv route10r150955 (by decide +kernel)

/-- Row (2,10), `t = 150999 + 177147z`: buyer `89063223058 + 104485552128z`. -/
def route10r150999 : Chain :=
  ⟨⟨89063223058, 104485552128⟩, 16,
    [⟨⟨75147094450, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32949174331, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5864245138, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨26389103122, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨46913961115, 55037657088⟩, true, 23, 23⟩], 16⟩

theorem row10r150999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89063223058 104485552128 :=
  path (face J) hinv route10r150999 (by decide +kernel)

/-- Row (2,10), `t = 151176 + 177147z`: buyer `89167621906 + 104485552128z`. -/
def route10r151176 : Chain :=
  ⟨⟨89167621906, 104485552128⟩, 16,
    [⟨⟨75235180978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨55666907371, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨65975593915, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨74222543179, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨55666907380, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r151176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89167621906 104485552128 :=
  path (face J) hinv route10r151176 (by decide +kernel)

/-- Row (2,10), `t = 151220 + 177147z`: buyer `89193574162 + 104485552128z`. -/
def route10r151220 : Chain :=
  ⟨⟨89193574162, 104485552128⟩, 16,
    [⟨⟨75257078194, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15874539931, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨32997398068, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16498699156, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨550577611, 644972544⟩, true, 15, 15⟩,
     ⟨⟨19820794258, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r151220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89193574162 104485552128 :=
  path (face J) hinv route10r151220 (by decide +kernel)

/-- Row (2,10), `t = 151409 + 177147z`: buyer `89305050898 + 104485552128z`. -/
def route10r151409 : Chain :=
  ⟨⟨89305050898, 104485552128⟩, 16,
    [⟨⟨66077278363, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2480695858, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨7840223947, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨19845566866, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r151409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89305050898 104485552128 :=
  path (face J) hinv route10r151409 (by decide +kernel)

/-- Row (2,10), `t = 151521 + 177147z`: buyer `89371111186 + 104485552128z`. -/
def route10r151521 : Chain :=
  ⟨⟨89371111186, 104485552128⟩, 16,
    [⟨⟨52960658482, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨87276475, 102036672⟩, false, 6, 6⟩,
     ⟨⟨12398654260, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨66126156724, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r151521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89371111186 104485552128 :=
  path (face J) hinv route10r151521 (by decide +kernel)

/-- Row (2,10), `t = 151544 + 177147z`: buyer `89384677138 + 104485552128z`. -/
def route10r151544 : Chain :=
  ⟨⟨89384677138, 104485552128⟩, 16,
    [⟨⟨42422805748, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨66136194235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨31388857867, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨79453046548, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨33068097010, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19863261586, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r151544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89384677138 104485552128 :=
  path (face J) hinv route10r151544 (by decide +kernel)

/-- Row (2,10), `t = 151639 + 177147z`: buyer `89440710418 + 104485552128z`. -/
def route10r151639 : Chain :=
  ⟨⟨89440710418, 104485552128⟩, 16,
    [⟨⟨75465599410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨66177653554, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2208412603, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨41878046395, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r151639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89440710418 104485552128 :=
  path (face J) hinv route10r151639 (by decide +kernel)

/-- Row (2,10), `t = 151669 + 177147z`: buyer `89458405138 + 104485552128z`. -/
def route10r151669 : Chain :=
  ⟨⟨89458405138, 104485552128⟩, 16,
    [⟨⟨75480529330, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨41886331435, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨33095372914, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17670796075, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨49643059483, 57982058496⟩, true, 31, 31⟩], 16⟩

theorem row10r151669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89458405138 104485552128 :=
  path (face J) hinv route10r151669 (by decide +kernel)

/-- Row (2,10), `t = 151734 + 177147z`: buyer `89496743698 + 104485552128z`. -/
def route10r151734 : Chain :=
  ⟨⟨89496743698, 104485552128⟩, 16,
    [⟨⟨42475993588, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨16554778219, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨66219112882, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37248250996, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r151734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89496743698 104485552128 :=
  path (face J) hinv route10r151734 (by decide +kernel)

/-- Row (2,10), `t = 151748 + 177147z`: buyer `89505001234 + 104485552128z`. -/
def route10r151748 : Chain :=
  ⟨⟨89505001234, 104485552128⟩, 16,
    [⟨⟨79560001099, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨8278152724, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨66225225259, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨66225222676, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r151748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89505001234 104485552128 :=
  path (face J) hinv route10r151748 (by decide +kernel)

/-- Row (2,10), `t = 151749 + 177147z`: buyer `89505591058 + 104485552128z`. -/
def route10r151749 : Chain :=
  ⟨⟨89505591058, 104485552128⟩, 16,
    [⟨⟨75520342450, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16556414770, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨49669244308, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨62862637339, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r151749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89505591058 104485552128 :=
  path (face J) hinv route10r151749 (by decide +kernel)

/-- Row (2,10), `t = 151959 + 177147z`: buyer `89629454098 + 104485552128z`. -/
def route10r151959 : Chain :=
  ⟨⟨89629454098, 104485552128⟩, 16,
    [⟨⟨42538979188, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨37303484626, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨24868989748, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨33158653003, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r151959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89629454098 104485552128 :=
  path (face J) hinv route10r151959 (by decide +kernel)

/-- Row (2,10), `t = 152007 + 177147z`: buyer `89657765650 + 104485552128z`. -/
def route10r152007 : Chain :=
  ⟨⟨89657765650, 104485552128⟩, 16,
    [⟨⟨53130527794, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨6996612628, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨13282631956, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨66338253874, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r152007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89657765650 104485552128 :=
  path (face J) hinv route10r152007 (by decide +kernel)

/-- Row (2,10), `t = 152097 + 177147z`: buyer `89710849810 + 104485552128z`. -/
def route10r152097 : Chain :=
  ⟨⟨89710849810, 104485552128⟩, 16,
    [⟨⟨75693529522, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10501132852, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨33188765554, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨84009062827, 97844723712⟩, true, 27, 27⟩], 16⟩

theorem row10r152097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89710849810 104485552128 :=
  path (face J) hinv route10r152097 (by decide +kernel)

/-- Row (2,10), `t = 152109 + 177147z`: buyer `89717927698 + 104485552128z`. -/
def route10r152109 : Chain :=
  ⟨⟨89717927698, 104485552128⟩, 16,
    [⟨⟨31505884075, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3500653771, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨5907353266, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨8297846011, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r152109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89717927698 104485552128 :=
  path (face J) hinv route10r152109 (by decide +kernel)

/-- Row (2,10), `t = 152268 + 177147z`: buyer `89811709714 + 104485552128z`. -/
def route10r152268 : Chain :=
  ⟨⟨89811709714, 104485552128⟩, 16,
    [⟨⟨70962338539, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨66452157883, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨277196635, 322486272⟩, true, 14, 14⟩,
     ⟨⟨15769408564, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r152268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89811709714 104485552128 :=
  path (face J) hinv route10r152268 (by decide +kernel)

/-- Row (2,10), `t = 152438 + 177147z`: buyer `89911979794 + 104485552128z`. -/
def route10r152438 : Chain :=
  ⟨⟨89911979794, 104485552128⟩, 16,
    [⟨⟨42673068532, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨26640586603, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨24947380594, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨16631586964, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨63148057138, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r152438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89911979794 104485552128 :=
  path (face J) hinv route10r152438 (by decide +kernel)

/-- Row (2,10), `t = 152567 + 177147z`: buyer `89988067090 + 104485552128z`. -/
def route10r152567 : Chain :=
  ⟨⟨89988067090, 104485552128⟩, 16,
    [⟨⟨79989392971, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨61720210, 71663616⟩, true, 15, 15⟩,
     ⟨⟨66582645652, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r152567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89988067090 104485552128 :=
  path (face J) hinv route10r152567 (by decide +kernel)

/-- Row (2,10), `t = 152616 + 177147z`: buyer `90016968466 + 104485552128z`. -/
def route10r152616 : Chain :=
  ⟨⟨90016968466, 104485552128⟩, 16,
    [⟨⟨75951817138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26671694356, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6244127803, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨74929533490, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨66604029931, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r152616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90016968466 104485552128 :=
  path (face J) hinv route10r152616 (by decide +kernel)

/-- Row (2,10), `t = 152685 + 177147z`: buyer `90057666322 + 104485552128z`. -/
def route10r152685 : Chain :=
  ⟨⟨90057666322, 104485552128⟩, 16,
    [⟨⟨66634142491, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r152685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90057666322 104485552128 :=
  path (face J) hinv route10r152685 (by decide +kernel)

/-- Row (2,10), `t = 152737 + 177147z`: buyer `90088337170 + 104485552128z`. -/
def route10r152737 : Chain :=
  ⟨⟨90088337170, 104485552128⟩, 16,
    [⟨⟨76012034482, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19003008619, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨84362558068, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨14060426347, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨16664209003, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r152737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90088337170 104485552128 :=
  path (face J) hinv route10r152737 (by decide +kernel)

/-- Row (2,10), `t = 152992 + 177147z`: buyer `90238742290 + 104485552128z`. -/
def route10r152992 : Chain :=
  ⟨⟨90238742290, 104485552128⟩, 16,
    [⟨⟨16692030388, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26110747, 30233088⟩, false, 9, 9⟩,
     ⟨⟨23766582331, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r152992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90238742290 104485552128 :=
  path (face J) hinv route10r152992 (by decide +kernel)

/-- Row (2,10), `t = 153002 + 177147z`: buyer `90244640530 + 104485552128z`. -/
def route10r153002 : Chain :=
  ⟨⟨90244640530, 104485552128⟩, 16,
    [⟨⟨42830952436, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨33386242843, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨50079364363, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨56339285140, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨557065675, 644972544⟩, true, 15, 15⟩,
     ⟨⟨20054364562, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r153002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90244640530 104485552128 :=
  path (face J) hinv route10r153002 (by decide +kernel)

/-- Row (2,10), `t = 153094 + 177147z`: buyer `90298904338 + 104485552128z`. -/
def route10r153094 : Chain :=
  ⟨⟨90298904338, 104485552128⟩, 16,
    [⟨⟨42856706548, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨33406317883, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8351579467, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨63419806612, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r153094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90298904338 104485552128 :=
  path (face J) hinv route10r153094 (by decide +kernel)

/-- Row (2,10), `t = 153414 + 177147z`: buyer `90487648018 + 104485552128z`. -/
def route10r153414 : Chain :=
  ⟨⟨90487648018, 104485552128⟩, 16,
    [⟨⟨76348953010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨75321324235, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨75321324082, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨8369036020, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨75321324244, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r153414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90487648018 104485552128 :=
  path (face J) hinv route10r153414 (by decide +kernel)

/-- Row (2,10), `t = 153571 + 177147z`: buyer `90580250386 + 104485552128z`. -/
def route10r153571 : Chain :=
  ⟨⟨90580250386, 104485552128⟩, 16,
    [⟨⟨42990236020, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨84823206571, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨16755201298, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨84823206580, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r153571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90580250386 104485552128 :=
  path (face J) hinv route10r153571 (by decide +kernel)

/-- Row (2,10), `t = 153665 + 177147z`: buyer `90635693842 + 104485552128z`. -/
def route10r153665 : Chain :=
  ⟨⟨90635693842, 104485552128⟩, 16,
    [⟨⟨80565061195, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨16765456987, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13427510194, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨47742258484, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r153665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90635693842 104485552128 :=
  path (face J) hinv route10r153665 (by decide +kernel)

/-- Row (2,10), `t = 153677 + 177147z`: buyer `90642771730 + 104485552128z`. -/
def route10r153677 : Chain :=
  ⟨⟨90642771730, 104485552128⟩, 16,
    [⟨⟨43019909236, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨33533532532, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3536739604, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨33533532091, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20142838162, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r153677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90642771730 104485552128 :=
  path (face J) hinv route10r153677 (by decide +kernel)

/-- Row (2,10), `t = 153708 + 177147z`: buyer `90661056274 + 104485552128z`. -/
def route10r153708 : Chain :=
  ⟨⟨90661056274, 104485552128⟩, 16,
    [⟨⟨53725070386, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨67080593899, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r153708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90661056274 104485552128 :=
  path (face J) hinv route10r153708 (by decide +kernel)

/-- Row (2,10), `t = 153726 + 177147z`: buyer `90671673106 + 104485552128z`. -/
def route10r153726 : Chain :=
  ⟨⟨90671673106, 104485552128⟩, 16,
    [⟨⟨71641815787, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨33544224667, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨279850843, 322486272⟩, true, 14, 14⟩,
     ⟨⟨15920403508, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r153726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90671673106 104485552128 :=
  path (face J) hinv route10r153726 (by decide +kernel)

/-- Row (2,10), `t = 153933 + 177147z`: buyer `90793766674 + 104485552128z`. -/
def route10r153933 : Chain :=
  ⟨⟨90793766674, 104485552128⟩, 16,
    [⟨⟨76607240626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16794696754, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10627894036, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨75576135403, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r153933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90793766674 104485552128 :=
  path (face J) hinv route10r153933 (by decide +kernel)

/-- Row (2,10), `t = 153978 + 177147z`: buyer `90820308754 + 104485552128z`. -/
def route10r153978 : Chain :=
  ⟨⟨90820308754, 104485552128⟩, 16,
    [⟨⟨53819442226, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨664437547, 764411904⟩, false, 20, 20⟩,
     ⟨⟨23919752242, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨67198425652, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r153978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90820308754 104485552128 :=
  path (face J) hinv route10r153978 (by decide +kernel)

/-- Row (2,10), `t = 154024 + 177147z`: buyer `90847440658 + 104485552128z`. -/
def route10r154024 : Chain :=
  ⟨⟨90847440658, 104485552128⟩, 16,
    [⟨⟨76652528050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨85073414923, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨67218500692, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨590787604, 679477248⟩, false, 23, 23⟩,
     ⟨⟨15951265300, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨75620813275, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r154024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90847440658 104485552128 :=
  path (face J) hinv route10r154024 (by decide +kernel)

/-- Row (2,10), `t = 154109 + 177147z`: buyer `90897575698 + 104485552128z`. -/
def route10r154109 : Chain :=
  ⟨⟨90897575698, 104485552128⟩, 16,
    [⟨⟨8406949483, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7093363627, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨20199461266, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r154109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 90897575698 104485552128 :=
  path (face J) hinv route10r154109 (by decide +kernel)

/-- Row (2,10), `t = 154293 + 177147z`: buyer `91006103314 + 104485552128z`. -/
def route10r154293 : Chain :=
  ⟨⟨91006103314, 104485552128⟩, 16,
    [⟨⟨71906056939, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨85221993394, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨31958247538, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨8416987003, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r154293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91006103314 104485552128 :=
  path (face J) hinv route10r154293 (by decide +kernel)

/-- Row (2,10), `t = 154343 + 177147z`: buyer `91035594514 + 104485552128z`. -/
def route10r154343 : Chain :=
  ⟨⟨91035594514, 104485552128⟩, 16,
    [⟨⟨67357716715, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨63937207666, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨20230132114, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r154343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91035594514 104485552128 :=
  path (face J) hinv route10r154343 (by decide +kernel)

/-- Row (2,10), `t = 154527 + 177147z`: buyer `91144122130 + 104485552128z`. -/
def route10r154527 : Chain :=
  ⟨⟨91144122130, 104485552128⟩, 16,
    [⟨⟨18003777211, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨67438016875, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r154527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91144122130 104485552128 :=
  path (face J) hinv route10r154527 (by decide +kernel)

/-- Row (2,10), `t = 154702 + 177147z`: buyer `91247341330 + 104485552128z`. -/
def route10r154702 : Chain :=
  ⟨⟨91247341330, 104485552128⟩, 16,
    [⟨⟨76989944242, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨67514389300, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37976844043, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2002685131, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨21361974706, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨42723949483, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r154702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91247341330 104485552128 :=
  path (face J) hinv route10r154702 (by decide +kernel)

/-- Row (2,10), `t = 154748 + 177147z`: buyer `91274473234 + 104485552128z`. -/
def route10r154748 : Chain :=
  ⟨⟨91274473234, 104485552128⟩, 16,
    [⟨⟨43319720692, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨67534464340, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨25325425099, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨7122775483, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨89135227, 102036672⟩, true, 6, 6⟩,
     ⟨⟨20283216274, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r154748_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91274473234 104485552128 :=
  path (face J) hinv route10r154748 (by decide +kernel)

/-- Row (2,10), `t = 154800 + 177147z`: buyer `91305144082 + 104485552128z`. -/
def route10r154800 : Chain :=
  ⟨⟨91305144082, 104485552128⟩, 16,
    [⟨⟨48094890706, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨593764075, 679477248⟩, true, 23, 23⟩,
     ⟨⟨67557157867, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r154800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91305144082 104485552128 :=
  path (face J) hinv route10r154800 (by decide +kernel)

/-- Row (2,10), `t = 155033 + 177147z`: buyer `91442573074 + 104485552128z`. -/
def route10r155033 : Chain :=
  ⟨⟨91442573074, 104485552128⟩, 16,
    [⟨⟨81282287179, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨16914710539, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨85630722292, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r155033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91442573074 104485552128 :=
  path (face J) hinv route10r155033 (by decide +kernel)

/-- Row (2,10), `t = 155102 + 177147z`: buyer `91483270930 + 104485552128z`. -/
def route10r155102 : Chain :=
  ⟨⟨91483270930, 104485552128⟩, 16,
    [⟨⟨77189009842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21417208372, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨396614962, 452984832⟩, false, 24, 24⟩,
     ⟨⟨25383357739, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨16922238715, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32125812562, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r155102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91483270930 104485552128 :=
  path (face J) hinv route10r155102 (by decide +kernel)

/-- Row (2,10), `t = 155116 + 177147z`: buyer `91491528466 + 104485552128z`. -/
def route10r155116 : Chain :=
  ⟨⟨91491528466, 104485552128⟩, 16,
    [⟨⟨67695064660, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33847532308, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5354785387, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨76156947739, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r155116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91491528466 104485552128 :=
  path (face J) hinv route10r155116 (by decide +kernel)

/-- Row (2,10), `t = 155324 + 177147z`: buyer `91614211858 + 104485552128z`. -/
def route10r155324 : Chain :=
  ⟨⟨91614211858, 104485552128⟩, 16,
    [⟨⟨33892919371, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨264788434, 301989888⟩, false, 25, 25⟩,
     ⟨⟨19064766898, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨20358713746, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r155324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91614211858 104485552128 :=
  path (face J) hinv route10r155324 (by decide +kernel)

/-- Row (2,10), `t = 155346 + 177147z`: buyer `91627187986 + 104485552128z`. -/
def route10r155346 : Chain :=
  ⟨⟨91627187986, 104485552128⟩, 16,
    [⟨⟨67795439851, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r155346_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91627187986 104485552128 :=
  path (face J) hinv route10r155346 (by decide +kernel)

/-- Row (2,10), `t = 155354 + 177147z`: buyer `91631906578 + 104485552128z`. -/
def route10r155354 : Chain :=
  ⟨⟨91631906578, 104485552128⟩, 16,
    [⟨⟨43489361908, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨27150194539, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨16949732788, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3178074898, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨64356016690, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r155354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91631906578 104485552128 :=
  path (face J) hinv route10r155354 (by decide +kernel)

/-- Row (2,10), `t = 155393 + 177147z`: buyer `91654909714 + 104485552128z`. -/
def route10r155393 : Chain :=
  ⟨⟨91654909714, 104485552128⟩, 16,
    [⟨⟨81471030859, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨25430981419, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2682173908, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨76292945236, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨16953987826, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r155393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91654909714 104485552128 :=
  path (face J) hinv route10r155393 (by decide +kernel)

/-- Row (2,10), `t = 155464 + 177147z`: buyer `91696787218 + 104485552128z`. -/
def route10r155464 : Chain :=
  ⟨⟨91696787218, 104485552128⟩, 16,
    [⟨⟨32200792219, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4240433458, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨38163901204, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨894466450, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨67846936690, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r155464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91696787218 104485552128 :=
  path (face J) hinv route10r155464 (by decide +kernel)

/-- Row (2,10), `t = 155499 + 177147z`: buyer `91717431058 + 104485552128z`. -/
def route10r155499 : Chain :=
  ⟨⟨91717431058, 104485552128⟩, 16,
    [⟨⟨18117023419, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨21472027570, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨33931105588, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r155499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91717431058 104485552128 :=
  path (face J) hinv route10r155499 (by decide +kernel)

/-- Row (2,10), `t = 155594 + 177147z`: buyer `91773464338 + 104485552128z`. -/
def route10r155594 : Chain :=
  ⟨⟨91773464338, 104485552128⟩, 16,
    [⟨⟨77433860530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33951835243, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2549262898, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨76391629300, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20394103186, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r155594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91773464338 104485552128 :=
  path (face J) hinv route10r155594 (by decide +kernel)

/-- Row (2,10), `t = 155744 + 177147z`: buyer `91861937938 + 104485552128z`. -/
def route10r155744 : Chain :=
  ⟨⟨91861937938, 104485552128⟩, 16,
    [⟨⟨81655055947, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨4032348436, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨33984566290, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r155744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91861937938 104485552128 :=
  path (face J) hinv route10r155744 (by decide +kernel)

/-- Row (2,10), `t = 155772 + 177147z`: buyer `91878453010 + 104485552128z`. -/
def route10r155772 : Chain :=
  ⟨⟨91878453010, 104485552128⟩, 16,
    [⟨⟨48396880594, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨89725051, 102036672⟩, false, 6, 6⟩,
     ⟨⟨50986013554, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨33990676084, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r155772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91878453010 104485552128 :=
  path (face J) hinv route10r155772 (by decide +kernel)

/-- Row (2,10), `t = 155892 + 177147z`: buyer `91949231890 + 104485552128z`. -/
def route10r155892 : Chain :=
  ⟨⟨91949231890, 104485552128⟩, 16,
    [⟨⟨68033721835, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r155892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91949231890 104485552128 :=
  path (face J) hinv route10r155892 (by decide +kernel)

/-- Row (2,10), `t = 155913 + 177147z`: buyer `91961618194 + 104485552128z`. -/
def route10r155913 : Chain :=
  ⟨⟨91961618194, 104485552128⟩, 16,
    [⟨⟨72661031659, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨34021443259, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨283832155, 322486272⟩, true, 14, 14⟩,
     ⟨⟨16146895924, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r155913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 91961618194 104485552128 :=
  path (face J) hinv route10r155913 (by decide +kernel)

/-- Row (2,10), `t = 156024 + 177147z`: buyer `92027088658 + 104485552128z`. -/
def route10r156024 : Chain :=
  ⟨⟨92027088658, 104485552128⟩, 16,
    [⟨⟨77647856050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨68091328459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨94678075, 107495424⟩, false, 14, 14⟩,
     ⟨⟨68091328468, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨76602744523, 86973087744⟩, true, 30, 30⟩], 16⟩

theorem row10r156024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92027088658 104485552128 :=
  path (face J) hinv route10r156024 (by decide +kernel)

/-- Row (2,10), `t = 156067 + 177147z`: buyer `92052451090 + 104485552128z`. -/
def route10r156067 : Chain :=
  ⟨⟨92052451090, 104485552128⟩, 16,
    [⟨⟨77669255602, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38311928020, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9577982260, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨34055047099, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨43100919028, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r156067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92052451090 104485552128 :=
  path (face J) hinv route10r156067 (by decide +kernel)

/-- Row (2,10), `t = 156283 + 177147z`: buyer `92179853074 + 104485552128z`. -/
def route10r156283 : Chain :=
  ⟨⟨92179853074, 104485552128⟩, 16,
    [⟨⟨43749422452, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨17051089915, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1138022875, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨4552091506, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨68204359666, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r156283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92179853074 104485552128 :=
  path (face J) hinv route10r156283 (by decide +kernel)

/-- Row (2,10), `t = 156594 + 177147z`: buyer `92363288338 + 104485552128z`. -/
def route10r156594 : Chain :=
  ⟨⟨92363288338, 104485552128⟩, 16,
    [⟨⟨77931524530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34170042187, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25627531636, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨25627531627, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨38441297467, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r156594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92363288338 104485552128 :=
  path (face J) hinv route10r156594 (by decide +kernel)

/-- Row (2,10), `t = 156616 + 177147z`: buyer `92376264466 + 104485552128z`. -/
def route10r156616 : Chain :=
  ⟨⟨92376264466, 104485552128⟩, 16,
    [⟨⟨77942473138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨68349685483, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨25631132059, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r156616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92376264466 104485552128 :=
  path (face J) hinv route10r156616 (by decide +kernel)

/-- Row (2,10), `t = 156683 + 177147z`: buyer `92415782674 + 104485552128z`. -/
def route10r156683 : Chain :=
  ⟨⟨92415782674, 104485552128⟩, 16,
    [⟨⟨34189462612, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨38463145300, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨10817759602, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨20536840594, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r156683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92415782674 104485552128 :=
  path (face J) hinv route10r156683 (by decide +kernel)

/-- Row (2,10), `t = 156800 + 177147z`: buyer `92484792082 + 104485552128z`. -/
def route10r156800 : Chain :=
  ⟨⟨92484792082, 104485552128⟩, 16,
    [⟨⟨68429985643, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20552176018, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r156800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92484792082 104485552128 :=
  path (face J) hinv route10r156800 (by decide +kernel)

/-- Row (2,10), `t = 156935 + 177147z`: buyer `92564418322 + 104485552128z`. -/
def route10r156935 : Chain :=
  ⟨⟨92564418322, 104485552128⟩, 16,
    [⟨⟨68488901524, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6420834523, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨34244450443, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20569870738, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r156935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92564418322 104485552128 :=
  path (face J) hinv route10r156935 (by decide +kernel)

/-- Row (2,10), `t = 157137 + 177147z`: buyer `92683562770 + 104485552128z`. -/
def route10r157137 : Chain :=
  ⟨⟨92683562770, 104485552128⟩, 16,
    [⟨⟨54923592754, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨43396418836, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨1356138100, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨34288528564, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r157137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92683562770 104485552128 :=
  path (face J) hinv route10r157137 (by decide +kernel)

/-- Row (2,10), `t = 157290 + 177147z`: buyer `92773805842 + 104485552128z`. -/
def route10r157290 : Chain :=
  ⟨⟨92773805842, 104485552128⟩, 16,
    [⟨⟨73302760171, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨77224306996, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2714917042, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨12217126699, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨34321914226, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r157290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92773805842 104485552128 :=
  path (face J) hinv route10r157290 (by decide +kernel)

/-- Row (2,10), `t = 157373 + 177147z`: buyer `92822761234 + 104485552128z`. -/
def route10r157373 : Chain :=
  ⟨⟨92822761234, 104485552128⟩, 16,
    [⟨⟨82509121099, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨17170012594, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3621799540, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨34340025403, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r157373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92822761234 104485552128 :=
  path (face J) hinv route10r157373 (by decide +kernel)

/-- Row (2,10), `t = 157510 + 177147z`: buyer `92903567122 + 104485552128z`. -/
def route10r157510 : Chain :=
  ⟨⟨92903567122, 104485552128⟩, 16,
    [⟨⟨68739839506, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32624572267, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r157510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92903567122 104485552128 :=
  path (face J) hinv route10r157510 (by decide +kernel)

/-- Row (2,10), `t = 157538 + 177147z`: buyer `92920082194 + 104485552128z`. -/
def route10r157538 : Chain :=
  ⟨⟨92920082194, 104485552128⟩, 16,
    [⟨⟨78401319346, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17188014772, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨34376029012, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨573580747, 644972544⟩, true, 15, 15⟩,
     ⟨⟨20648907154, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r157538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92920082194 104485552128 :=
  path (face J) hinv route10r157538 (by decide +kernel)

/-- Row (2,10), `t = 157662 + 177147z`: buyer `92993220370 + 104485552128z`. -/
def route10r157662 : Chain :=
  ⟨⟨92993220370, 104485552128⟩, 16,
    [⟨⟨78463029682, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨68806174411, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17201543572, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6450578866, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨68806174420, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r157662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 92993220370 104485552128 :=
  path (face J) hinv route10r157662 (by decide +kernel)

/-- Row (2,10), `t = 157683 + 177147z`: buyer `93005606674 + 104485552128z`. -/
def route10r157683 : Chain :=
  ⟨⟨93005606674, 104485552128⟩, 16,
    [⟨⟨78473480626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32660405083, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨34407669547, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨382739122, 429981696⟩, true, 16, 16⟩,
     ⟨⟨34407669556, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r157683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93005606674 104485552128 :=
  path (face J) hinv route10r157683 (by decide +kernel)

/-- Row (2,10), `t = 157737 + 177147z`: buyer `93037457170 + 104485552128z`. -/
def route10r157737 : Chain :=
  ⟨⟨93037457170, 104485552128⟩, 16,
    [⟨⟨78500354482, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58082826475, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨17209726363, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨38721884338, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨58082826484, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r157737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93037457170 104485552128 :=
  path (face J) hinv route10r157737 (by decide +kernel)

/-- Row (2,10), `t = 157754 + 177147z`: buyer `93047484178 + 104485552128z`. -/
def route10r157754 : Chain :=
  ⟨⟨93047484178, 104485552128⟩, 16,
    [⟨⟨68846324491, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2584652338, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨12908685835, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨58089086155, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨20677218706, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r157754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93047484178 104485552128 :=
  path (face J) hinv route10r157754 (by decide +kernel)

/-- Row (2,10), `t = 157772 + 177147z`: buyer `93058101010 + 104485552128z`. -/
def route10r157772 : Chain :=
  ⟨⟨93058101010, 104485552128⟩, 16,
    [⟨⟨34427089972, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨43571785492, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨20679578002, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r157772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93058101010 104485552128 :=
  path (face J) hinv route10r157772 (by decide +kernel)

/-- Row (2,10), `t = 157831 + 177147z`: buyer `93092900626 + 104485552128z`. -/
def route10r157831 : Chain :=
  ⟨⟨93092900626, 104485552128⟩, 16,
    [⟨⟨43588079668, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨68879928466, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14529359890, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r157831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93092900626 104485552128 :=
  path (face J) hinv route10r157831 (by decide +kernel)

/-- Row (2,10), `t = 158191 + 177147z`: buyer `93305237266 + 104485552128z`. -/
def route10r158191 : Chain :=
  ⟨⟨93305237266, 104485552128⟩, 16,
    [⟨⟨44283540340, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨69037037362, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24574218868, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r158191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93305237266 104485552128 :=
  path (face J) hinv route10r158191 (by decide +kernel)

/-- Row (2,10), `t = 158211 + 177147z`: buyer `93317033746 + 104485552128z`. -/
def route10r158211 : Chain :=
  ⟨⟨93317033746, 104485552128⟩, 16,
    [⟨⟨78736247218, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10923255892, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨69045765643, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r158211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93317033746 104485552128 :=
  path (face J) hinv route10r158211 (by decide +kernel)

/-- Row (2,10), `t = 158229 + 177147z`: buyer `93327650578 + 104485552128z`. -/
def route10r158229 : Chain :=
  ⟨⟨93327650578, 104485552128⟩, 16,
    [⟨⟨78745205170, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7282999099, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1365562315, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨6473776978, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨34526810548, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r158229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93327650578 104485552128 :=
  path (face J) hinv route10r158229 (by decide +kernel)

/-- Row (2,10), `t = 158467 + 177147z`: buyer `93468028690 + 104485552128z`. -/
def route10r158467 : Chain :=
  ⟨⟨93468028690, 104485552128⟩, 16,
    [⟨⟨65645583931, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨34578743572, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1367616331, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨69157487602, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r158467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93468028690 104485552128 :=
  path (face J) hinv route10r158467 (by decide +kernel)

/-- Row (2,10), `t = 158661 + 177147z`: buyer `93582454546 + 104485552128z`. -/
def route10r158661 : Chain :=
  ⟨⟨93582454546, 104485552128⟩, 16,
    [⟨⟨8655268987, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17310537874, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2163817234, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨77897420884, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r158661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93582454546 104485552128 :=
  path (face J) hinv route10r158661 (by decide +kernel)

/-- Row (2,10), `t = 158685 + 177147z`: buyer `93596610322 + 104485552128z`. -/
def route10r158685 : Chain :=
  ⟨⟨93596610322, 104485552128⟩, 16,
    [⟨⟨78972139954, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨87647854555, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨8656578226, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨34626312532, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨77909203378, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨16433972731, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r158685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93596610322 104485552128 :=
  path (face J) hinv route10r158685 (by decide +kernel)

/-- Row (2,10), `t = 158708 + 177147z`: buyer `93610176274 + 104485552128z`. -/
def route10r158708 : Chain :=
  ⟨⟨93610176274, 104485552128⟩, 16,
    [⟨⟨78983586226, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69262663339, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10957569787, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨20802261394, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r158708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93610176274 104485552128 :=
  path (face J) hinv route10r158708 (by decide +kernel)

/-- Row (2,10), `t = 158747 + 177147z`: buyer `93633179410 + 104485552128z`. -/
def route10r158747 : Chain :=
  ⟨⟨93633179410, 104485552128⟩, 16,
    [⟨⟨34639841746, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8659960363, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨91438651, 102036672⟩, true, 6, 6⟩,
     ⟨⟨38969821963, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨32880787282, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r158747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93633179410 104485552128 :=
  path (face J) hinv route10r158747 (by decide +kernel)

/-- Row (2,10), `t = 158824 + 177147z`: buyer `93678595858 + 104485552128z`. -/
def route10r158824 : Chain :=
  ⟨⟨93678595858, 104485552128⟩, 16,
    [⟨⟨79041315250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34656643675, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨38988724123, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨43862314555, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨24672551995, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r158824_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93678595858 104485552128 :=
  path (face J) hinv route10r158824 (by decide +kernel)

/-- Row (2,10), `t = 158829 + 177147z`: buyer `93681544978 + 104485552128z`. -/
def route10r158829 : Chain :=
  ⟨⟨93681544978, 104485552128⟩, 16,
    [⟨⟨79043803570, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨58484927323, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨17328867355, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨69315469426, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16448885812, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r158829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93681544978 104485552128 :=
  path (face J) hinv route10r158829 (by decide +kernel)

/-- Row (2,10), `t = 158849 + 177147z`: buyer `93693341458 + 104485552128z`. -/
def route10r158849 : Chain :=
  ⟨⟨93693341458, 104485552128⟩, 16,
    [⟨⟨83282970187, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨91497403, 102036672⟩, false, 6, 6⟩,
     ⟨⟨1370913076, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨69324197707, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r158849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93693341458 104485552128 :=
  path (face J) hinv route10r158849 (by decide +kernel)

/-- Row (2,10), `t = 158872 + 177147z`: buyer `93706907410 + 104485552128z`. -/
def route10r158872 : Chain :=
  ⟨⟨93706907410, 104485552128⟩, 16,
    [⟨⟨69334235227, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r158872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93706907410 104485552128 :=
  path (face J) hinv route10r158872 (by decide +kernel)

/-- Row (2,10), `t = 158934 + 177147z`: buyer `93743476498 + 104485552128z`. -/
def route10r158934 : Chain :=
  ⟨⟨93743476498, 104485552128⟩, 16,
    [⟨⟨79096058290, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨65839039723, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨20831883634, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨6502621195, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨8670161611, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨21946346578, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r158934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93743476498 104485552128 :=
  path (face J) hinv route10r158934 (by decide +kernel)

/-- Row (2,10), `t = 158978 + 177147z`: buyer `93769428754 + 104485552128z`. -/
def route10r158978 : Chain :=
  ⟨⟨93769428754, 104485552128⟩, 16,
    [⟨⟨79117955506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69380495092, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2604706354, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨37044712594, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨20837650834, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r158978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93769428754 104485552128 :=
  path (face J) hinv route10r158978 (by decide +kernel)

/-- Row (2,10), `t = 159076 + 177147z`: buyer `93827231506 + 104485552128z`. -/
def route10r159076 : Chain :=
  ⟨⟨93827231506, 104485552128⟩, 16,
    [⟨⟨69423263668, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨34711631659, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨43931909035, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r159076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93827231506 104485552128 :=
  path (face J) hinv route10r159076 (by decide +kernel)

/-- Row (2,10), `t = 159099 + 177147z`: buyer `93840797458 + 104485552128z`. -/
def route10r159099 : Chain :=
  ⟨⟨93840797458, 104485552128⟩, 16,
    [⟨⟨69433301179, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r159099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93840797458 104485552128 :=
  path (face J) hinv route10r159099 (by decide +kernel)

/-- Row (2,10), `t = 159102 + 177147z`: buyer `93842566930 + 104485552128z`. -/
def route10r159102 : Chain :=
  ⟨⟨93842566930, 104485552128⟩, 16,
    [⟨⟨79179665842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17358652603, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r159102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93842566930 104485552128 :=
  path (face J) hinv route10r159102 (by decide +kernel)

/-- Row (2,10), `t = 159201 + 177147z`: buyer `93900959506 + 104485552128z`. -/
def route10r159201 : Chain :=
  ⟨⟨93900959506, 104485552128⟩, 16,
    [⟨⟨79228934578, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12365558452, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨16487411275, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨34738907698, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r159201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93900959506 104485552128 :=
  path (face J) hinv route10r159201 (by decide +kernel)

/-- Row (2,10), `t = 159257 + 177147z`: buyer `93933989650 + 104485552128z`. -/
def route10r159257 : Chain :=
  ⟨⟨93933989650, 104485552128⟩, 16,
    [⟨⟨69502254571, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20874219922, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r159257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93933989650 104485552128 :=
  path (face J) hinv route10r159257 (by decide +kernel)

/-- Row (2,10), `t = 159321 + 177147z`: buyer `93971738386 + 104485552128z`. -/
def route10r159321 : Chain :=
  ⟨⟨93971738386, 104485552128⟩, 16,
    [⟨⟨65999355355, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨8691273010, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨58666094002, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨34765092532, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r159321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93971738386 104485552128 :=
  path (face J) hinv route10r159321 (by decide +kernel)

/-- Row (2,10), `t = 159327 + 177147z`: buyer `93975277330 + 104485552128z`. -/
def route10r159327 : Chain :=
  ⟨⟨93975277330, 104485552128⟩, 16,
    [⟨⟨33000920434, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨78224403988, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨8250230107, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨34766401771, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r159327_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 93975277330 104485552128 :=
  path (face J) hinv route10r159327 (by decide +kernel)

/-- Row (2,10), `t = 159464 + 177147z`: buyer `94056083218 + 104485552128z`. -/
def route10r159464 : Chain :=
  ⟨⟨94056083218, 104485552128⟩, 16,
    [⟨⟨79359820210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69592592242, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2612668978, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨37157958802, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨20901351826, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r159464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94056083218 104485552128 :=
  path (face J) hinv route10r159464 (by decide +kernel)

/-- Row (2,10), `t = 159504 + 177147z`: buyer `94079676178 + 104485552128z`. -/
def route10r159504 : Chain :=
  ⟨⟨94079676178, 104485552128⟩, 16,
    [⟨⟨79379726770, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69610048795, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨49556372635, 55037657088⟩, true, 23, 23⟩], 16⟩

theorem row10r159504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94079676178 104485552128 :=
  path (face J) hinv route10r159504 (by decide +kernel)

/-- Row (2,10), `t = 159554 + 177147z`: buyer `94109167378 + 104485552128z`. -/
def route10r159554 : Chain :=
  ⟨⟨94109167378, 104485552128⟩, 16,
    [⟨⟨34815934747, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2614143538, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨11015979355, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨20913148306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r159554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94109167378 104485552128 :=
  path (face J) hinv route10r159554 (by decide +kernel)

/-- Row (2,10), `t = 159622 + 177147z`: buyer `94149275410 + 104485552128z`. -/
def route10r159622 : Chain :=
  ⟨⟨94149275410, 104485552128⟩, 16,
    [⟨⟨44684128756, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨24796516978, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨22041348427, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨69661545643, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r159622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94149275410 104485552128 :=
  path (face J) hinv route10r159622 (by decide +kernel)

/-- Row (2,10), `t = 159738 + 177147z`: buyer `94217694994 + 104485552128z`. -/
def route10r159738 : Chain :=
  ⟨⟨94217694994, 104485552128⟩, 16,
    [⟨⟨79496180146, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12407268475, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨34856084827, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r159738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94217694994 104485552128 :=
  path (face J) hinv route10r159738 (by decide +kernel)

/-- Row (2,10), `t = 159797 + 177147z`: buyer `94252494610 + 104485552128z`. -/
def route10r159797 : Chain :=
  ⟨⟨94252494610, 104485552128⟩, 16,
    [⟨⟨79525542322, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69737918068, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1379094571, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨16549134868, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨47126247346, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨20944998802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r159797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94252494610 104485552128 :=
  path (face J) hinv route10r159797 (by decide +kernel)

/-- Row (2,10), `t = 159815 + 177147z`: buyer `94263111442 + 104485552128z`. -/
def route10r159815 : Chain :=
  ⟨⟨94263111442, 104485552128⟩, 16,
    [⟨⟨78463995220, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨34872895252, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3269332756, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨69745772683, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨20947358098, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r159815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94263111442 104485552128 :=
  path (face J) hinv route10r159815 (by decide +kernel)

/-- Row (2,10), `t = 159918 + 177147z`: buyer `94323863314 + 104485552128z`. -/
def route10r159918 : Chain :=
  ⟨⟨94323863314, 104485552128⟩, 16,
    [⟨⟨55895622706, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨68155003, 75497472⟩, true, 23, 23⟩,
     ⟨⟨17447681044, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨69790724155, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r159918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94323863314 104485552128 :=
  path (face J) hinv route10r159918 (by decide +kernel)

/-- Row (2,10), `t = 160119 + 177147z`: buyer `94442417938 + 104485552128z`. -/
def route10r160119 : Chain :=
  ⟨⟨94442417938, 104485552128⟩, 16,
    [⟨⟨79685790130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69878443339, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨69878443348, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r160119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94442417938 104485552128 :=
  path (face J) hinv route10r160119 (by decide +kernel)

/-- Row (2,10), `t = 160211 + 177147z`: buyer `94496681746 + 104485552128z`. -/
def route10r160211 : Chain :=
  ⟨⟨94496681746, 104485552128⟩, 16,
    [⟨⟨69918593419, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4369912075, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨20999262610, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r160211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94496681746 104485552128 :=
  path (face J) hinv route10r160211 (by decide +kernel)

/-- Row (2,10), `t = 160229 + 177147z`: buyer `94507298578 + 104485552128z`. -/
def route10r160229 : Chain :=
  ⟨⟨94507298578, 104485552128⟩, 16,
    [⟨⟨34963224436, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨777837844, 859963392⟩, false, 17, 17⟩,
     ⟨⟨21001621906, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r160229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94507298578 104485552128 :=
  path (face J) hinv route10r160229 (by decide +kernel)

/-- Row (2,10), `t = 160287 + 177147z`: buyer `94541508370 + 104485552128z`. -/
def route10r160287 : Chain :=
  ⟨⟨94541508370, 104485552128⟩, 16,
    [⟨⟨74699463403, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨34975880434, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨291794779, 322486272⟩, true, 14, 14⟩,
     ⟨⟨16599880756, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r160287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94541508370 104485552128 :=
  path (face J) hinv route10r160287 (by decide +kernel)

/-- Row (2,10), `t = 160395 + 177147z`: buyer `94605209362 + 104485552128z`. -/
def route10r160395 : Chain :=
  ⟨⟨94605209362, 104485552128⟩, 16,
    [⟨⟨44900519284, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨88592349682, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨69998893579, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r160395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94605209362 104485552128 :=
  path (face J) hinv route10r160395 (by decide +kernel)

/-- Row (2,10), `t = 160481 + 177147z`: buyer `94655934226 + 104485552128z`. -/
def route10r160481 : Chain :=
  ⟨⟨94655934226, 104485552128⟩, 16,
    [⟨⟨70036425172, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14773308436, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨21034652050, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r160481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94655934226 104485552128 :=
  path (face J) hinv route10r160481 (by decide +kernel)

/-- Row (2,10), `t = 160504 + 177147z`: buyer `94669500178 + 104485552128z`. -/
def route10r160504 : Chain :=
  ⟨⟨94669500178, 104485552128⟩, 16,
    [⟨⟨79877390770, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨70046462683, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨35023231243, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22163138587, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r160504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94669500178 104485552128 :=
  path (face J) hinv route10r160504 (by decide +kernel)

/-- Row (2,10), `t = 160557 + 177147z`: buyer `94700760850 + 104485552128z`. -/
def route10r160557 : Chain :=
  ⟨⟨94700760850, 104485552128⟩, 16,
    [⟨⟨35034796315, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r160557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94700760850 104485552128 :=
  path (face J) hinv route10r160557 (by decide +kernel)

/-- Row (2,10), `t = 160580 + 177147z`: buyer `94714326802 + 104485552128z`. -/
def route10r160580 : Chain :=
  ⟨⟨94714326802, 104485552128⟩, 16,
    [⟨⟨17519907538, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨52559722612, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨21047628178, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r160580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94714326802 104485552128 :=
  path (face J) hinv route10r160580 (by decide +kernel)

/-- Row (2,10), `t = 160594 + 177147z`: buyer `94722584338 + 104485552128z`. -/
def route10r160594 : Chain :=
  ⟨⟨94722584338, 104485552128⟩, 16,
    [⟨⟨44956226548, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨24947511922, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4380358699, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨35042869972, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r160594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94722584338 104485552128 :=
  path (face J) hinv route10r160594 (by decide +kernel)

/-- Row (2,10), `t = 160714 + 177147z`: buyer `94793363218 + 104485552128z`. -/
def route10r160714 : Chain :=
  ⟨⟨94793363218, 104485552128⟩, 16,
    [⟨⟨79981900210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨66576408724, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9863171659, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨9863171506, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨70138109611, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r160714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94793363218 104485552128 :=
  path (face J) hinv route10r160714 (by decide +kernel)

/-- Row (2,10), `t = 160742 + 177147z`: buyer `94809878290 + 104485552128z`. -/
def route10r160742 : Chain :=
  ⟨⟨94809878290, 104485552128⟩, 16,
    [⟨⟨44997657076, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨88784010388, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨35075164690, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21068861842, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r160742_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94809878290 104485552128 :=
  path (face J) hinv route10r160742 (by decide +kernel)

/-- Row (2,10), `t = 160882 + 177147z`: buyer `94892453650 + 104485552128z`. -/
def route10r160882 : Chain :=
  ⟨⟨94892453650, 104485552128⟩, 16,
    [⟨⟨45036848116, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨37488376747, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨19746963883, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨17552856754, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨78987855538, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r160882_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94892453650 104485552128 :=
  path (face J) hinv route10r160882 (by decide +kernel)

/-- Row (2,10), `t = 160922 + 177147z`: buyer `94916046610 + 104485552128z`. -/
def route10r160922 : Chain :=
  ⟨⟨94916046610, 104485552128⟩, 16,
    [⟨⟨35114441851, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2636556850, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨37497697426, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21092454802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r160922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94916046610 104485552128 :=
  path (face J) hinv route10r160922 (by decide +kernel)

/-- Row (2,10), `t = 161010 + 177147z`: buyer `94967951122 + 104485552128z`. -/
def route10r161010 : Chain :=
  ⟨⟨94967951122, 104485552128⟩, 16,
    [⟨⟨16674756850, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨70267288123, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r161010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94967951122 104485552128 :=
  path (face J) hinv route10r161010 (by decide +kernel)

/-- Row (2,10), `t = 161011 + 177147z`: buyer `94968540946 + 104485552128z`. -/
def route10r161011 : Chain :=
  ⟨⟨94968540946, 104485552128⟩, 16,
    [⟨⟨80129706418, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨35133862267, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25012290619, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r161011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94968540946 104485552128 :=
  path (face J) hinv route10r161011 (by decide +kernel)

/-- Row (2,10), `t = 161048 + 177147z`: buyer `94990364434 + 104485552128z`. -/
def route10r161048 : Chain :=
  ⟨⟨94990364434, 104485552128⟩, 16,
    [⟨⟨35141935924, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8785484011, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨35141936050, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4169673010, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨21108969874, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r161048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94990364434 104485552128 :=
  path (face J) hinv route10r161048 (by decide +kernel)

/-- Row (2,10), `t = 161113 + 177147z`: buyer `95028702994 + 104485552128z`. -/
def route10r161113 : Chain :=
  ⟨⟨95028702994, 104485552128⟩, 16,
    [⟨⟨80180468146, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨66741695371, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨70312238740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39550634299, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r161113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95028702994 104485552128 :=
  path (face J) hinv route10r161113 (by decide +kernel)

/-- Row (2,10), `t = 161226 + 177147z`: buyer `95095353106 + 104485552128z`. -/
def route10r161226 : Chain :=
  ⟨⟨95095353106, 104485552128⟩, 16,
    [⟨⟨80236704178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨59367560779, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨195669451, 214990848⟩, true, 15, 15⟩,
     ⟨⟨35180776756, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨66788505883, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r161226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95095353106 104485552128 :=
  path (face J) hinv route10r161226 (by decide +kernel)

/-- Row (2,10), `t = 161260 + 177147z`: buyer `95115407122 + 104485552128z`. -/
def route10r161260 : Chain :=
  ⟨⟨95115407122, 104485552128⟩, 16,
    [⟨⟨50101942843, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨70376391595, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r161260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95115407122 104485552128 :=
  path (face J) hinv route10r161260 (by decide +kernel)

/-- Row (2,10), `t = 161283 + 177147z`: buyer `95128973074 + 104485552128z`. -/
def route10r161283 : Chain :=
  ⟨⟨95128973074, 104485552128⟩, 16,
    [⟨⟨80265071026, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28186362388, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨50109088690, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨89082824347, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨70386429115, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r161283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95128973074 104485552128 :=
  path (face J) hinv route10r161283 (by decide +kernel)

/-- Row (2,10), `t = 161300 + 177147z`: buyer `95139000082 + 104485552128z`. -/
def route10r161300 : Chain :=
  ⟨⟨95139000082, 104485552128⟩, 16,
    [⟨⟨70393848148, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨70393849138, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6599423188, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨21142000018, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r161300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95139000082 104485552128 :=
  path (face J) hinv route10r161300 (by decide +kernel)

/-- Row (2,10), `t = 161310 + 177147z`: buyer `95144898322 + 104485552128z`. -/
def route10r161310 : Chain :=
  ⟨⟨95144898322, 104485552128⟩, 16,
    [⟨⟨37588107979, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨13199664628, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4399888267, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17599553074, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨29699245810, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r161310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95144898322 104485552128 :=
  path (face J) hinv route10r161310 (by decide +kernel)

/-- Row (2,10), `t = 161372 + 177147z`: buyer `95181467410 + 104485552128z`. -/
def route10r161372 : Chain :=
  ⟨⟨95181467410, 104485552128⟩, 16,
    [⟨⟨70425269947, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6267092500, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨6267092491, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨21151437202, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r161372_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95181467410 104485552128 :=
  path (face J) hinv route10r161372 (by decide +kernel)

/-- Row (2,10), `t = 161462 + 177147z`: buyer `95234551570 + 104485552128z`. -/
def route10r161462 : Chain :=
  ⟨⟨95234551570, 104485552128⟩, 16,
    [⟨⟨80354152882, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨35232273595, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2645404210, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨2477269234, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨21163233682, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r161462_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95234551570 104485552128 :=
  path (face J) hinv route10r161462 (by decide +kernel)

/-- Row (2,10), `t = 161487 + 177147z`: buyer `95249297170 + 104485552128z`. -/
def route10r161487 : Chain :=
  ⟨⟨95249297170, 104485552128⟩, 16,
    [⟨⟨44597750482, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨696839851, 764411904⟩, true, 20, 20⟩,
     ⟨⟨70475457547, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r161487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95249297170 104485552128 :=
  path (face J) hinv route10r161487 (by decide +kernel)

/-- Row (2,10), `t = 161510 + 177147z`: buyer `95262863122 + 104485552128z`. -/
def route10r161510 : Chain :=
  ⟨⟨95262863122, 104485552128⟩, 16,
    [⟨⟨45212647924, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨28226033515, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨59472136459, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨70485495067, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r161510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95262863122 104485552128 :=
  path (face J) hinv route10r161510 (by decide +kernel)

/-- Row (2,10), `t = 161728 + 177147z`: buyer `95391444754 + 104485552128z`. -/
def route10r161728 : Chain :=
  ⟨⟨95391444754, 104485552128⟩, 16,
    [⟨⟨80486531506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9925401556, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨16749115156, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨17645158324, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r161728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95391444754 104485552128 :=
  path (face J) hinv route10r161728 (by decide +kernel)

/-- Row (2,10), `t = 161741 + 177147z`: buyer `95399112466 + 104485552128z`. -/
def route10r161741 : Chain :=
  ⟨⟨95399112466, 104485552128⟩, 16,
    [⟨⟨35293153339, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11166974299, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨21199802770, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r161741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95399112466 104485552128 :=
  path (face J) hinv route10r161741 (by decide +kernel)

/-- Row (2,10), `t = 161757 + 177147z`: buyer `95408549650 + 104485552128z`. -/
def route10r161757 : Chain :=
  ⟨⟨95408549650, 104485552128⟩, 16,
    [⟨⟨80500963762, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨70593289291, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35296644619, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨52944966676, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨79417450459, 86973087744⟩, true, 30, 30⟩], 16⟩

theorem row10r161757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95408549650 104485552128 :=
  path (face J) hinv route10r161757 (by decide +kernel)

/-- Row (2,10), `t = 161885 + 177147z`: buyer `95484047122 + 104485552128z`. -/
def route10r161885 : Chain :=
  ⟨⟨95484047122, 104485552128⟩, 16,
    [⟨⟨4415571892, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨79480294228, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨19870073515, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨21218677138, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r161885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95484047122 104485552128 :=
  path (face J) hinv route10r161885 (by decide +kernel)

/-- Row (2,10), `t = 161921 + 177147z`: buyer `95505280786 + 104485552128z`. -/
def route10r161921 : Chain :=
  ⟨⟨95505280786, 104485552128⟩, 16,
    [⟨⟨80582580658, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨70664861170, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21223395730, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r161921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95505280786 104485552128 :=
  path (face J) hinv route10r161921 (by decide +kernel)

/-- Row (2,10), `t = 162197 + 177147z`: buyer `95668072210 + 104485552128z`. -/
def route10r162197 : Chain :=
  ⟨⟨95668072210, 104485552128⟩, 16,
    [⟨⟨85038286411, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨37794793906, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨16797686194, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨17696327851, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨70785311410, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r162197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95668072210 104485552128 :=
  path (face J) hinv route10r162197 (by decide +kernel)

/-- Row (2,10), `t = 162232 + 177147z`: buyer `95688716050 + 104485552128z`. -/
def route10r162232 : Chain :=
  ⟨⟨95688716050, 104485552128⟩, 16,
    [⟨⟨50403932731, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4200327739, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨35400292948, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r162232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95688716050 104485552128 :=
  path (face J) hinv route10r162232 (by decide +kernel)

/-- Row (2,10), `t = 162290 + 177147z`: buyer `95722925842 + 104485552128z`. -/
def route10r162290 : Chain :=
  ⟨⟨95722925842, 104485552128⟩, 16,
    [⟨⟨35412948946, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5602439188, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨39839567572, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨21271761298, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r162290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95722925842 104485552128 :=
  path (face J) hinv route10r162290 (by decide +kernel)

/-- Row (2,10), `t = 162413 + 177147z`: buyer `95795474194 + 104485552128z`. -/
def route10r162413 : Chain :=
  ⟨⟨95795474194, 104485552128⟩, 16,
    [⟨⟨85151532619, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨2214986770, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨8859947122, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨29902321522, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨50460167476, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r162413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95795474194 104485552128 :=
  path (face J) hinv route10r162413 (by decide +kernel)

/-- Row (2,10), `t = 162474 + 177147z`: buyer `95831453458 + 104485552128z`. -/
def route10r162474 : Chain :=
  ⟨⟨95831453458, 104485552128⟩, 16,
    [⟨⟨75718679275, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨35453099026, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16826373172, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r162474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95831453458 104485552128 :=
  path (face J) hinv route10r162474 (by decide +kernel)

/-- Row (2,10), `t = 162530 + 177147z`: buyer `95864483602 + 104485552128z`. -/
def route10r162530 : Chain :=
  ⟨⟨95864483602, 104485552128⟩, 16,
    [⟨⟨85212874315, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨39898483444, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨70930637236, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r162530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95864483602 104485552128 :=
  path (face J) hinv route10r162530 (by decide +kernel)

/-- Row (2,10), `t = 162602 + 177147z`: buyer `95906950930 + 104485552128z`. -/
def route10r162602 : Chain :=
  ⟨⟨95906950930, 104485552128⟩, 16,
    [⟨⟨85250623051, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨70962059035, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r162602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95906950930 104485552128 :=
  path (face J) hinv route10r162602 (by decide +kernel)

/-- Row (2,10), `t = 162603 + 177147z`: buyer `95907540754 + 104485552128z`. -/
def route10r162603 : Chain :=
  ⟨⟨95907540754, 104485552128⟩, 16,
    [⟨⟨80921987506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨79832807371, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1403311051, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨35481247723, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r162603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95907540754 104485552128 :=
  path (face J) hinv route10r162603 (by decide +kernel)

/-- Row (2,10), `t = 162654 + 177147z`: buyer `95937621778 + 104485552128z`. -/
def route10r162654 : Chain :=
  ⟨⟨95937621778, 104485552128⟩, 16,
    [⟨⟨80947368370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12633760891, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨35492375764, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨70984752562, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨17746188139, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r162654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95937621778 104485552128 :=
  path (face J) hinv route10r162654 (by decide +kernel)

/-- Row (2,10), `t = 162720 + 177147z`: buyer `95976550162 + 104485552128z`. -/
def route10r162720 : Chain :=
  ⟨⟨95976550162, 104485552128⟩, 16,
    [⟨⟨75833323579, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨39945125179, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨39945125323, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8876694484, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r162720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 95976550162 104485552128 :=
  path (face J) hinv route10r162720 (by decide +kernel)

/-- Row (2,10), `t = 162786 + 177147z`: buyer `96015478546 + 104485552128z`. -/
def route10r162786 : Chain :=
  ⟨⟨96015478546, 104485552128⟩, 16,
    [⟨⟨45569846260, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨71042359186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35521179508, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29970995284, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r162786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96015478546 104485552128 :=
  path (face J) hinv route10r162786 (by decide +kernel)

/-- Row (2,10), `t = 162830 + 177147z`: buyer `96041430802 + 104485552128z`. -/
def route10r162830 : Chain :=
  ⟨⟨96041430802, 104485552128⟩, 16,
    [⟨⟨35530780699, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21342540178, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r162830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96041430802 104485552128 :=
  path (face J) hinv route10r162830 (by decide +kernel)

/-- Row (2,10), `t = 162981 + 177147z`: buyer `96130494226 + 104485552128z`. -/
def route10r162981 : Chain :=
  ⟨⟨96130494226, 104485552128⟩, 16,
    [⟨⟨81110104498, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨71127459892, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13336398676, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7120777330, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨22505172859, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r162981_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96130494226 104485552128 :=
  path (face J) hinv route10r162981 (by decide +kernel)

/-- Row (2,10), `t = 163016 + 177147z`: buyer `96151138066 + 104485552128z`. -/
def route10r163016 : Chain :=
  ⟨⟨96151138066, 104485552128⟩, 16,
    [⟨⟨85467678283, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨53357050315, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨45020011636, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨71142734386, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r163016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96151138066 104485552128 :=
  path (face J) hinv route10r163016 (by decide +kernel)

/-- Row (2,10), `t = 163059 + 177147z`: buyer `96176500498 + 104485552128z`. -/
def route10r163059 : Chain :=
  ⟨⟨96176500498, 104485552128⟩, 16,
    [⟨⟨45646268788, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨71161500178, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30021257899, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨312721435, 339738624⟩, false, 22, 22⟩,
     ⟨⟨4221739378, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨16886957563, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r163059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96176500498 104485552128 :=
  path (face J) hinv route10r163059 (by decide +kernel)

/-- Row (2,10), `t = 163073 + 177147z`: buyer `96184758034 + 104485552128z`. -/
def route10r163073 : Chain :=
  ⟨⟨96184758034, 104485552128⟩, 16,
    [⟨⟨45650187892, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨71167609972, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3335981716, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2814734539, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨21374390674, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r163073_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96184758034 104485552128 :=
  path (face J) hinv route10r163073 (by decide +kernel)

/-- Row (2,10), `t = 163530 + 177147z`: buyer `96454307602 + 104485552128z`. -/
def route10r163530 : Chain :=
  ⟨⟨96454307602, 104485552128⟩, 16,
    [⟨⟨81383322034, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨71367051115, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30107974420, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨26762644180, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨26762644171, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r163530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96454307602 104485552128 :=
  path (face J) hinv route10r163530 (by decide +kernel)

/-- Row (2,10), `t = 163694 + 177147z`: buyer `96551038738 + 104485552128z`. -/
def route10r163694 : Chain :=
  ⟨⟨96551038738, 104485552128⟩, 16,
    [⟨⟨60276338155, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨71438623003, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨21455786386, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r163694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96551038738 104485552128 :=
  path (face J) hinv route10r163694 (by decide +kernel)

/-- Row (2,10), `t = 163780 + 177147z`: buyer `96601763602 + 104485552128z`. -/
def route10r163780 : Chain :=
  ⟨⟨96601763602, 104485552128⟩, 16,
    [⟨⟨81507738034, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨71476154587, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨20102668210, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨111807595, 120932352⟩, true, 11, 11⟩,
     ⟨⟨38163659698, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨25442439796, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r163780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96601763602 104485552128 :=
  path (face J) hinv route10r163780 (by decide +kernel)

/-- Row (2,10), `t = 163927 + 177147z`: buyer `96688467730 + 104485552128z`. -/
def route10r163927 : Chain :=
  ⟨⟨96688467730, 104485552128⟩, 16,
    [⟨⟨17885076859, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4471269211, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4471269202, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨25465275451, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r163927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96688467730 104485552128 :=
  path (face J) hinv route10r163927 (by decide +kernel)

/-- Row (2,10), `t = 164060 + 177147z`: buyer `96766914322 + 104485552128z`. -/
def route10r164060 : Chain :=
  ⟨⟨96766914322, 104485552128⟩, 16,
    [⟨⟨86015034955, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨38228904370, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨707942674, 764411904⟩, true, 20, 20⟩,
     ⟨⟨35799175243, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r164060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96766914322 104485552128 :=
  path (face J) hinv route10r164060 (by decide +kernel)

/-- Row (2,10), `t = 164298 + 177147z`: buyer `96907292434 + 104485552128z`. -/
def route10r164298 : Chain :=
  ⟨⟨96907292434, 104485552128⟩, 16,
    [⟨⟨20166248530, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨17925554251, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5041562068, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨10083124171, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨60498745588, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r164298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96907292434 104485552128 :=
  path (face J) hinv route10r164298 (by decide +kernel)

/-- Row (2,10), `t = 164378 + 177147z`: buyer `96954478354 + 104485552128z`. -/
def route10r164378 : Chain :=
  ⟨⟨96954478354, 104485552128⟩, 16,
    [⟨⟨46015504372, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨71737130098, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21545439634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r164378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96954478354 104485552128 :=
  path (face J) hinv route10r164378 (by decide +kernel)

/-- Row (2,10), `t = 164421 + 177147z`: buyer `96979840786 + 104485552128z`. -/
def route10r164421 : Chain :=
  ⟨⟨96979840786, 104485552128⟩, 16,
    [⟨⟨76626047035, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨71755895899, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r164421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 96979840786 104485552128 :=
  path (face J) hinv route10r164421 (by decide +kernel)

/-- Row (2,10), `t = 164594 + 177147z`: buyer `97081880338 + 104485552128z`. -/
def route10r164594 : Chain :=
  ⟨⟨97081880338, 104485552128⟩, 16,
    [⟨⟨81912836530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨35915697748, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14796811, 15925248⟩, false, 16, 16⟩,
     ⟨⟨35915697460, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨21573751186, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r164594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97081880338 104485552128 :=
  path (face J) hinv route10r164594 (by decide +kernel)

/-- Row (2,10), `t = 164717 + 177147z`: buyer `97154428690 + 104485552128z`. -/
def route10r164717 : Chain :=
  ⟨⟨97154428690, 104485552128⟩, 16,
    [⟨⟨86359492171, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨71885074411, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r164717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97154428690 104485552128 :=
  path (face J) hinv route10r164717 (by decide +kernel)

/-- Row (2,10), `t = 164786 + 177147z`: buyer `97195126546 + 104485552128z`. -/
def route10r164786 : Chain :=
  ⟨⟨97195126546, 104485552128⟩, 16,
    [⟨⟨71915186971, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r164786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97195126546 104485552128 :=
  path (face J) hinv route10r164786 (by decide +kernel)

/-- Row (2,10), `t = 164895 + 177147z`: buyer `97259417362 + 104485552128z`. -/
def route10r164895 : Chain :=
  ⟨⟨97259417362, 104485552128⟩, 16,
    [⟨⟨19211736763, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨17990688907, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5692366450, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨71962756084, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r164895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97259417362 104485552128 :=
  path (face J) hinv route10r164895 (by decide +kernel)

/-- Row (2,10), `t = 164934 + 177147z`: buyer `97282420498 + 104485552128z`. -/
def route10r164934 : Chain :=
  ⟨⟨97282420498, 104485552128⟩, 16,
    [⟨⟨82082042290, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8997472027, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r164934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97282420498 104485552128 :=
  path (face J) hinv route10r164934 (by decide +kernel)

/-- Row (2,10), `t = 165240 + 177147z`: buyer `97462906642 + 104485552128z`. -/
def route10r165240 : Chain :=
  ⟨⟨97462906642, 104485552128⟩, 16,
    [⟨⟨81127483732, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨27042494923, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨72113318875, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r165240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97462906642 104485552128 :=
  path (face J) hinv route10r165240 (by decide +kernel)

/-- Row (2,10), `t = 165310 + 177147z`: buyer `97504194322 + 104485552128z`. -/
def route10r165310 : Chain :=
  ⟨⟨97504194322, 104485552128⟩, 16,
    [⟨⟨82269163954, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨60871388491, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨45653541364, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨18035966962, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r165310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97504194322 104485552128 :=
  path (face J) hinv route10r165310 (by decide +kernel)

/-- Row (2,10), `t = 165600 + 177147z`: buyer `97675243282 + 104485552128z`. -/
def route10r165600 : Chain :=
  ⟨⟨97675243282, 104485552128⟩, 16,
    [⟨⟨36135213940, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨200977867, 214990848⟩, false, 15, 15⟩,
     ⟨⟨15244543378, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨68600445211, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r165600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97675243282 104485552128 :=
  path (face J) hinv route10r165600 (by decide +kernel)

/-- Row (2,10), `t = 165674 + 177147z`: buyer `97718890258 + 104485552128z`. -/
def route10r165674 : Chain :=
  ⟨⟨97718890258, 104485552128⟩, 16,
    [⟨⟨54227041876, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨36151361236, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨13556760436, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨21715308946, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r165674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97718890258 104485552128 :=
  path (face J) hinv route10r165674 (by decide +kernel)

/-- Row (2,10), `t = 165717 + 177147z`: buyer `97744252690 + 104485552128z`. -/
def route10r165717 : Chain :=
  ⟨⟨97744252690, 104485552128⟩, 16,
    [⟨⟨77230026811, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨40680837163, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨72321488299, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r165717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97744252690 104485552128 :=
  path (face J) hinv route10r165717 (by decide +kernel)

/-- Row (2,10), `t = 165728 + 177147z`: buyer `97750740754 + 104485552128z`. -/
def route10r165728 : Chain :=
  ⟨⟨97750740754, 104485552128⟩, 16,
    [⟨⟨82477187506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18081572212, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1695147220, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨61025305492, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨21722386834, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r165728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97750740754 104485552128 :=
  path (face J) hinv route10r165728 (by decide +kernel)

/-- Row (2,10), `t = 165778 + 177147z`: buyer `97780231954 + 104485552128z`. -/
def route10r165778 : Chain :=
  ⟨⟨97780231954, 104485552128⟩, 16,
    [⟨⟨46407414772, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨36174054772, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18087027634, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨25752818260, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨4292136379, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨54261082162, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r165778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97780231954 104485552128 :=
  path (face J) hinv route10r165778 (by decide +kernel)

/-- Row (2,10), `t = 165836 + 177147z`: buyer `97814441746 + 104485552128z`. -/
def route10r165836 : Chain :=
  ⟨⟨97814441746, 104485552128⟩, 16,
    [⟨⟨82530935218, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨36186710770, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27140033044, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨21736542610, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r165836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97814441746 104485552128 :=
  path (face J) hinv route10r165836 (by decide +kernel)

/-- Row (2,10), `t = 165849 + 177147z`: buyer `97822109458 + 104485552128z`. -/
def route10r165849 : Chain :=
  ⟨⟨97822109458, 104485552128⟩, 16,
    [⟨⟨82537404850, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨72379094923, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨68703593995, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6785540146, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨30534930676, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r165849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97822109458 104485552128 :=
  path (face J) hinv route10r165849 (by decide +kernel)

/-- Row (2,10), `t = 165879 + 177147z`: buyer `97839804178 + 104485552128z`. -/
def route10r165879 : Chain :=
  ⟨⟨97839804178, 104485552128⟩, 16,
    [⟨⟨77305524283, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨81441210763, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨424172971, 452984832⟩, true, 24, 24⟩,
     ⟨⟨36196093675, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r165879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97839804178 104485552128 :=
  path (face J) hinv route10r165879 (by decide +kernel)

/-- Row (2,10), `t = 165895 + 177147z`: buyer `97849241362 + 104485552128z`. -/
def route10r165895 : Chain :=
  ⟨⟨97849241362, 104485552128⟩, 16,
    [⟨⟨72399169972, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13574844370, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2416030651, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨61086799666, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r165895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97849241362 104485552128 :=
  path (face J) hinv route10r165895 (by decide +kernel)

/-- Row (2,10), `t = 165957 + 177147z`: buyer `97885810450 + 104485552128z`. -/
def route10r165957 : Chain :=
  ⟨⟨97885810450, 104485552128⟩, 16,
    [⟨⟨82591152562, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨45832222171, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨91664444404, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨2719050292, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨4526639227, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r165957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97885810450 104485552128 :=
  path (face J) hinv route10r165957 (by decide +kernel)

/-- Row (2,10), `t = 166079 + 177147z`: buyer `97957768978 + 104485552128z`. -/
def route10r166079 : Chain :=
  ⟨⟨97957768978, 104485552128⟩, 16,
    [⟨⟨72479470132, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2264983444, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨201559195, 214990848⟩, false, 15, 15⟩,
     ⟨⟨21768393106, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r166079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97957768978 104485552128 :=
  path (face J) hinv route10r166079 (by decide +kernel)

/-- Row (2,10), `t = 166129 + 177147z`: buyer `97987260178 + 104485552128z`. -/
def route10r166129 : Chain :=
  ⟨⟨97987260178, 104485552128⟩, 16,
    [⟨⟨54375968116, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨40781976148, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨18125322706, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r166129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 97987260178 104485552128 :=
  path (face J) hinv route10r166129 (by decide +kernel)

/-- Row (2,10), `t = 166246 + 177147z`: buyer `98056269586 + 104485552128z`. -/
def route10r166246 : Chain :=
  ⟨⟨98056269586, 104485552128⟩, 16,
    [⟨⟨91824069547, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨17217013042, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨72552351250, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r166246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98056269586 104485552128 :=
  path (face J) hinv route10r166246 (by decide +kernel)

/-- Row (2,10), `t = 166289 + 177147z`: buyer `98081632018 + 104485552128z`. -/
def route10r166289 : Chain :=
  ⟨⟨98081632018, 104485552128⟩, 16,
    [⟨⟨46550462068, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨29061224299, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨18142779259, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨68885865010, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r166289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98081632018 104485552128 :=
  path (face J) hinv route10r166289 (by decide +kernel)

/-- Row (2,10), `t = 166336 + 177147z`: buyer `98109353746 + 104485552128z`. -/
def route10r166336 : Chain :=
  ⟨⟨98109353746, 104485552128⟩, 16,
    [⟨⟨81665582059, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1134244171, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨36295814260, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨36295814251, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨77518501723, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r166336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98109353746 104485552128 :=
  path (face J) hinv route10r166336 (by decide +kernel)

/-- Row (2,10), `t = 166533 + 177147z`: buyer `98225549074 + 104485552128z`. -/
def route10r166533 : Chain :=
  ⟨⟨98225549074, 104485552128⟩, 16,
    [⟨⟨58207732786, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨61321726891, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨72677602036, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r166533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98225549074 104485552128 :=
  path (face J) hinv route10r166533 (by decide +kernel)

/-- Row (2,10), `t = 166542 + 177147z`: buyer `98230857490 + 104485552128z`. -/
def route10r166542 : Chain :=
  ⟨⟨98230857490, 104485552128⟩, 16,
    [⟨⟨82882286002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12935750779, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨13627786699, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9085191220, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r166542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98230857490 104485552128 :=
  path (face J) hinv route10r166542 (by decide +kernel)

/-- Row (2,10), `t = 166600 + 177147z`: buyer `98265067282 + 104485552128z`. -/
def route10r166600 : Chain :=
  ⟨⟨98265067282, 104485552128⟩, 16,
    [⟨⟨36353420884, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1704066580, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨25880511547, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r166600_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98265067282 104485552128 :=
  path (face J) hinv route10r166600 (by decide +kernel)

/-- Row (2,10), `t = 166741 + 177147z`: buyer `98348232466 + 104485552128z`. -/
def route10r166741 : Chain :=
  ⟨⟨98348232466, 104485552128⟩, 16,
    [⟨⟨82981321138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17268276754, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨36384188059, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨77707245403, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r166741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98348232466 104485552128 :=
  path (face J) hinv route10r166741 (by decide +kernel)

/-- Row (2,10), `t = 166833 + 177147z`: buyer `98402496274 + 104485552128z`. -/
def route10r166833 : Chain :=
  ⟨⟨98402496274, 104485552128⟩, 16,
    [⟨⟨51833413675, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨36404263099, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r166833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98402496274 104485552128 :=
  path (face J) hinv route10r166833 (by decide +kernel)

/-- Row (2,10), `t = 166898 + 177147z`: buyer `98440834834 + 104485552128z`. -/
def route10r166898 : Chain :=
  ⟨⟨98440834834, 104485552128⟩, 16,
    [⟨⟨72836893108, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13656917458, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨21875741074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r166898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98440834834 104485552128 :=
  path (face J) hinv route10r166898 (by decide +kernel)

/-- Row (2,10), `t = 167221 + 177147z`: buyer `98631347986 + 104485552128z`. -/
def route10r167221 : Chain :=
  ⟨⟨98631347986, 104485552128⟩, 16,
    [⟨⟨54733391092, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨15393766258, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨6494245138, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨34635974059, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨18244463698, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r167221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98631347986 104485552128 :=
  path (face J) hinv route10r167221 (by decide +kernel)

/-- Row (2,10), `t = 167577 + 177147z`: buyer `98841325330 + 104485552128z`. -/
def route10r167577 : Chain :=
  ⟨⟨98841325330, 104485552128⟩, 16,
    [⟨⟨78096849643, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨29286318610, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨18283304530, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨305065819, 322486272⟩, true, 14, 14⟩,
     ⟨⟨17354855476, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r167577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98841325330 104485552128 :=
  path (face J) hinv route10r167577 (by decide +kernel)

/-- Row (2,10), `t = 167634 + 177147z`: buyer `98874945298 + 104485552128z`. -/
def route10r167634 : Chain :=
  ⟨⟨98874945298, 104485552128⟩, 16,
    [⟨⟨69443034283, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨96557563, 102036672⟩, false, 6, 6⟩,
     ⟨⟨1714642804, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨9144761716, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r167634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 98874945298 104485552128 :=
  path (face J) hinv route10r167634 (by decide +kernel)

/-- Row (2,10), `t = 167870 + 177147z`: buyer `99014143762 + 104485552128z`. -/
def route10r167870 : Chain :=
  ⟨⟨99014143762, 104485552128⟩, 16,
    [⟨⟨83543183794, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨36630543700, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨120730555, 127401984⟩, false, 19, 19⟩,
     ⟨⟨41209361236, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨54945814996, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨22003143058, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r167870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99014143762 104485552128 :=
  path (face J) hinv route10r167870 (by decide +kernel)

/-- Row (2,10), `t = 167898 + 177147z`: buyer `99030658834 + 104485552128z`. -/
def route10r167898 : Chain :=
  ⟨⟨99030658834, 104485552128⟩, 16,
    [⟨⟨83557118386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29342417428, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨27477490123, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨73273306996, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r167898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99030658834 104485552128 :=
  path (face J) hinv route10r167898 (by decide +kernel)

/-- Row (2,10), `t = 167931 + 177147z`: buyer `99050123026 + 104485552128z`. -/
def route10r167931 : Chain :=
  ⟨⟨99050123026, 104485552128⟩, 16,
    [⟨⟨83573541298, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨36643854322, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r167931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99050123026 104485552128 :=
  path (face J) hinv route10r167931 (by decide +kernel)

/-- Row (2,10), `t = 167944 + 177147z`: buyer `99057790738 + 104485552128z`. -/
def route10r167944 : Chain :=
  ⟨⟨99057790738, 104485552128⟩, 16,
    [⟨⟨69571452475, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1087053940, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨52178589460, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨73293382036, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r167944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99057790738 104485552128 :=
  path (face J) hinv route10r167944 (by decide +kernel)

/-- Row (2,10), `t = 168023 + 177147z`: buyer `99104386834 + 104485552128z`. -/
def route10r168023 : Chain :=
  ⟨⟨99104386834, 104485552128⟩, 16,
    [⟨⟨83619326386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨36663929362, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22023197074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r168023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99104386834 104485552128 :=
  path (face J) hinv route10r168023 (by decide +kernel)

/-- Row (2,10), `t = 168059 + 177147z`: buyer `99125620498 + 104485552128z`. -/
def route10r168059 : Chain :=
  ⟨⟨99125620498, 104485552128⟩, 16,
    [⟨⟨73343569627, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10313939476, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3437979787, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨26107159060, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨22027915666, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r168059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99125620498 104485552128 :=
  path (face J) hinv route10r168059 (by decide +kernel)

/-- Row (2,10), `t = 168063 + 177147z`: buyer `99127979794 + 104485552128z`. -/
def route10r168063 : Chain :=
  ⟨⟨99127979794, 104485552128⟩, 16,
    [⟨⟨82513479700, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨27504493012, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨36672657643, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r168063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99127979794 104485552128 :=
  path (face J) hinv route10r168063 (by decide +kernel)

/-- Row (2,10), `t = 168109 + 177147z`: buyer `99155111698 + 104485552128z`. -/
def route10r168109 : Chain :=
  ⟨⟨99155111698, 104485552128⟩, 16,
    [⟨⟨83662125490, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨69639804091, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨92853072091, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨36682695163, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r168109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99155111698 104485552128 :=
  path (face J) hinv route10r168109 (by decide +kernel)

/-- Row (2,10), `t = 168473 + 177147z`: buyer `99369807634 + 104485552128z`. -/
def route10r168473 : Chain :=
  ⟨⟨99369807634, 104485552128⟩, 16,
    [⟨⟨83843275186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18381061243, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨23263530706, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨22082179474, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r168473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99369807634 104485552128 :=
  path (face J) hinv route10r168473 (by decide +kernel)

/-- Row (2,10), `t = 168516 + 177147z`: buyer `99395170066 + 104485552128z`. -/
def route10r168516 : Chain :=
  ⟨⟨99395170066, 104485552128⟩, 16,
    [⟨⟨83864674738, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨82735887115, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨39267227764, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨6894657172, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨73543010779, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r168516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99395170066 104485552128 :=
  path (face J) hinv route10r168516 (by decide +kernel)

/-- Row (2,10), `t = 168655 + 177147z`: buyer `99477155602 + 104485552128z`. -/
def route10r168655 : Chain :=
  ⟨⟨99477155602, 104485552128⟩, 16,
    [⟨⟨34932992914, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨36801836155, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r168655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99477155602 104485552128 :=
  path (face J) hinv route10r168655 (by decide +kernel)

/-- Row (2,10), `t = 168766 + 177147z`: buyer `99542626066 + 104485552128z`. -/
def route10r168766 : Chain :=
  ⟨⟨99542626066, 104485552128⟩, 16,
    [⟨⟨46607978548, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨7767996427, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨73652114251, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r168766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99542626066 104485552128 :=
  path (face J) hinv route10r168766 (by decide +kernel)

/-- Row (2,10), `t = 168797 + 177147z`: buyer `99560910610 + 104485552128z`. -/
def route10r168797 : Chain :=
  ⟨⟨99560910610, 104485552128⟩, 16,
    [⟨⟨10359231058, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨73665643186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7769423314, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨22124646802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r168797_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99560910610 104485552128 :=
  path (face J) hinv route10r168797 (by decide +kernel)

/-- Row (2,10), `t = 168812 + 177147z`: buyer `99569757970 + 104485552128z`. -/
def route10r168812 : Chain :=
  ⟨⟨99569757970, 104485552128⟩, 16,
    [⟨⟨88506451531, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨13813535476, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨73672189291, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r168812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99569757970 104485552128 :=
  path (face J) hinv route10r168812 (by decide +kernel)

/-- Row (2,10), `t = 168878 + 177147z`: buyer `99608686354 + 104485552128z`. -/
def route10r168878 : Chain :=
  ⟨⟨99608686354, 104485552128⟩, 16,
    [⟨⟨73700992603, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2766907954, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨23319454708, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨18425247922, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22135263634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r168878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99608686354 104485552128 :=
  path (face J) hinv route10r168878 (by decide +kernel)

/-- Row (2,10), `t = 169085 + 177147z`: buyer `99730779922 + 104485552128z`. -/
def route10r169085 : Chain :=
  ⟨⟨99730779922, 104485552128⟩, 16,
    [⟨⟨73791330283, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨22162395538, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r169085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99730779922 104485552128 :=
  path (face J) hinv route10r169085 (by decide +kernel)

/-- Row (2,10), `t = 169146 + 177147z`: buyer `99766759186 + 104485552128z`. -/
def route10r169146 : Chain :=
  ⟨⟨99766759186, 104485552128⟩, 16,
    [⟨⟨84178203058, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11678230612, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨5190324724, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨36908975764, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r169146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99766759186 104485552128 :=
  path (face J) hinv route10r169146 (by decide +kernel)

/-- Row (2,10), `t = 169155 + 177147z`: buyer `99772067602 + 104485552128z`. -/
def route10r169155 : Chain :=
  ⟨⟨99772067602, 104485552128⟩, 16,
    [⟨⟨83049614164, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨288366715, 301989888⟩, false, 25, 25⟩,
     ⟨⟨20762403499, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨36910939627, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r169155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99772067602 104485552128 :=
  path (face J) hinv route10r169155 (by decide +kernel)

/-- Row (2,10), `t = 169290 + 177147z`: buyer `99851693842 + 104485552128z`. -/
def route10r169290 : Chain :=
  ⟨⟨99851693842, 104485552128⟩, 16,
    [⟨⟨36940397563, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r169290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99851693842 104485552128 :=
  path (face J) hinv route10r169290 (by decide +kernel)

/-- Row (2,10), `t = 169337 + 177147z`: buyer `99879415570 + 104485552128z`. -/
def route10r169337 : Chain :=
  ⟨⟨99879415570, 104485552128⟩, 16,
    [⟨⟨83138969908, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨36950653234, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨22195425682, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r169337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99879415570 104485552128 :=
  path (face J) hinv route10r169337 (by decide +kernel)

/-- Row (2,10), `t = 169393 + 177147z`: buyer `99912445714 + 104485552128z`. -/
def route10r169393 : Chain :=
  ⟨⟨99912445714, 104485552128⟩, 16,
    [⟨⟨84301126066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18481436434, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨93562271956, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2466973972, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨62374847986, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r169393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99912445714 104485552128 :=
  path (face J) hinv route10r169393 (by decide +kernel)

/-- Row (2,10), `t = 169427 + 177147z`: buyer `99932499730 + 104485552128z`. -/
def route10r169427 : Chain :=
  ⟨⟨99932499730, 104485552128⟩, 16,
    [⟨⟨73940583835, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22207222162, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r169427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99932499730 104485552128 :=
  path (face J) hinv route10r169427 (by decide +kernel)

/-- Row (2,10), `t = 169579 + 177147z`: buyer `100022152978 + 104485552128z`. -/
def route10r169579 : Chain :=
  ⟨⟨100022152978, 104485552128⟩, 16,
    [⟨⟨47471451508, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨74006918740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1300902868, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨23416251634, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r169579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100022152978 104485552128 :=
  path (face J) hinv route10r169579 (by decide +kernel)

/-- Row (2,10), `t = 169585 + 177147z`: buyer `100025691922 + 104485552128z`. -/
def route10r169585 : Chain :=
  ⟨⟨100025691922, 104485552128⟩, 16,
    [⟨⟨47473131124, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨26344215154, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨18502384276, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨74009537227, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r169585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100025691922 104485552128 :=
  path (face J) hinv route10r169585 (by decide +kernel)

/-- Row (2,10), `t = 169625 + 177147z`: buyer `100049284882 + 104485552128z`. -/
def route10r169625 : Chain :=
  ⟨⟨100049284882, 104485552128⟩, 16,
    [⟨⟨74026993780, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39525643540, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨11711301778, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨975941803, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨22233174418, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r169625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100049284882 104485552128 :=
  path (face J) hinv route10r169625 (by decide +kernel)

/-- Row (2,10), `t = 169661 + 177147z`: buyer `100070518546 + 104485552128z`. -/
def route10r169661 : Chain :=
  ⟨⟨100070518546, 104485552128⟩, 16,
    [⟨⟨84434500018, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37021352338, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6941503540, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨6941503531, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨22237893010, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r169661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100070518546 104485552128 :=
  path (face J) hinv route10r169661 (by decide +kernel)

/-- Row (2,10), `t = 169701 + 177147z`: buyer `100094111506 + 104485552128z`. -/
def route10r169701 : Chain :=
  ⟨⟨100094111506, 104485552128⟩, 16,
    [⟨⟨84454406578, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13181117563, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨37030080619, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r169701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100094111506 104485552128 :=
  path (face J) hinv route10r169701 (by decide +kernel)

/-- Row (2,10), `t = 169749 + 177147z`: buyer `100122423058 + 104485552128z`. -/
def route10r169749 : Chain :=
  ⟨⟨100122423058, 104485552128⟩, 16,
    [⟨⟨52739383339, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨18520277275, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r169749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100122423058 104485552128 :=
  path (face J) hinv route10r169749 (by decide +kernel)

/-- Row (2,10), `t = 169784 + 177147z`: buyer `100143066898 + 104485552128z`. -/
def route10r169784 : Chain :=
  ⟨⟨100143066898, 104485552128⟩, 16,
    [⟨⟨89016059467, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨97795963, 102036672⟩, false, 6, 6⟩,
     ⟨⟨41679215380, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2604951028, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨37048191796, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r169784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100143066898 104485552128 :=
  path (face J) hinv route10r169784 (by decide +kernel)

/-- Row (2,10), `t = 169934 + 177147z`: buyer `100231540498 + 104485552128z`. -/
def route10r169934 : Chain :=
  ⟨⟨100231540498, 104485552128⟩, 16,
    [⟨⟨84570362290, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37080922834, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1303626187, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨20858018932, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨70395814450, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r169934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100231540498 104485552128 :=
  path (face J) hinv route10r169934 (by decide +kernel)

/-- Row (2,10), `t = 170017 + 177147z`: buyer `100280495890 + 104485552128z`. -/
def route10r170017 : Chain :=
  ⟨⟨100280495890, 104485552128⟩, 16,
    [⟨⟨47594063476, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨37099034011, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨46953464923, 48922361856⟩, true, 26, 26⟩], 16⟩

theorem row10r170017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100280495890 104485552128 :=
  path (face J) hinv route10r170017 (by decide +kernel)

/-- Row (2,10), `t = 170129 + 177147z`: buyer `100346556178 + 104485552128z`. -/
def route10r170129 : Chain :=
  ⟨⟨100346556178, 104485552128⟩, 16,
    [⟨⟨84667406770, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18561736594, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7830732628, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5220488404, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨22299234706, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r170129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100346556178 104485552128 :=
  path (face J) hinv route10r170129 (by decide +kernel)

/-- Row (2,10), `t = 170143 + 177147z`: buyer `100354813714 + 104485552128z`. -/
def route10r170143 : Chain :=
  ⟨⟨100354813714, 104485552128⟩, 16,
    [⟨⟨84674374066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37126528084, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨74253056212, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨70482393172, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨79292692315, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r170143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100354813714 104485552128 :=
  path (face J) hinv route10r170143 (by decide +kernel)

/-- Row (2,10), `t = 170330 + 177147z`: buyer `100465110802 + 104485552128z`. -/
def route10r170330 : Chain :=
  ⟨⟨100465110802, 104485552128⟩, 16,
    [⟨⟨20906624692, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨37167332788, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r170330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100465110802 104485552128 :=
  path (face J) hinv route10r170330 (by decide +kernel)

/-- Row (2,10), `t = 170404 + 177147z`: buyer `100508757778 + 104485552128z`. -/
def route10r170404 : Chain :=
  ⟨⟨100508757778, 104485552128⟩, 16,
    [⟨⟨47060342002, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2941271371, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨29780372692, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨74366960203, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r170404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100508757778 104485552128 :=
  path (face J) hinv route10r170404 (by decide +kernel)

/-- Row (2,10), `t = 170580 + 177147z`: buyer `100612566802 + 104485552128z`. -/
def route10r170580 : Chain :=
  ⟨⟨100612566802, 104485552128⟩, 16,
    [⟨⟨26498783026, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨18610942258, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨83749240180, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r170580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100612566802 104485552128 :=
  path (face J) hinv route10r170580 (by decide +kernel)

/-- Row (2,10), `t = 170582 + 177147z`: buyer `100613746450 + 104485552128z`. -/
def route10r170582 : Chain :=
  ⟨⟨100613746450, 104485552128⟩, 16,
    [⟨⟨84892848562, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨74444641867, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨245361979, 254803968⟩, true, 20, 20⟩,
     ⟨⟨74444641876, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r170582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100613746450 104485552128 :=
  path (face J) hinv route10r170582 (by decide +kernel)

/-- Row (2,10), `t = 170793 + 177147z`: buyer `100738199314 + 104485552128z`. -/
def route10r170793 : Chain :=
  ⟨⟨100738199314, 104485552128⟩, 16,
    [⟨⟨83853815860, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13975635979, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨55902543931, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨37268362603, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r170793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100738199314 104485552128 :=
  path (face J) hinv route10r170793 (by decide +kernel)

/-- Row (2,10), `t = 171063 + 177147z`: buyer `100897451794 + 104485552128z`. -/
def route10r171063 : Chain :=
  ⟨⟨100897451794, 104485552128⟩, 16,
    [⟨⟨35431752619, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨74654557147, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37327278475, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r171063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100897451794 104485552128 :=
  path (face J) hinv route10r171063 (by decide +kernel)

/-- Row (2,10), `t = 171146 + 177147z`: buyer `100946407186 + 104485552128z`. -/
def route10r171146 : Chain :=
  ⟨⟨100946407186, 104485552128⟩, 16,
    [⟨⟨47910111220, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨37345389652, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4668173524, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨9336346930, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨623125963, 644972544⟩, true, 15, 15⟩,
     ⟨⟨22432534930, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r171146_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 100946407186 104485552128 :=
  path (face J) hinv route10r171146 (by decide +kernel)

/-- Row (2,10), `t = 171263 + 177147z`: buyer `101015416594 + 104485552128z`. -/
def route10r171263 : Chain :=
  ⟨⟨101015416594, 104485552128⟩, 16,
    [⟨⟨74741839732, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4671364978, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1313821387, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨22447870354, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r171263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101015416594 104485552128 :=
  path (face J) hinv route10r171263 (by decide +kernel)

/-- Row (2,10), `t = 171330 + 177147z`: buyer `101054934802 + 104485552128z`. -/
def route10r171330 : Chain :=
  ⟨⟨101054934802, 104485552128⟩, 16,
    [⟨⟨85265101234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23658036859, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨3326911435, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨74771079499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37385539732, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r171330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101054934802 104485552128 :=
  path (face J) hinv route10r171330 (by decide +kernel)

/-- Row (2,10), `t = 171398 + 177147z`: buyer `101095042834 + 104485552128z`. -/
def route10r171398 : Chain :=
  ⟨⟨101095042834, 104485552128⟩, 16,
    [⟨⟨47980655092, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨74800755604, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4675047211, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨22465565074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r171398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101095042834 104485552128 :=
  path (face J) hinv route10r171398 (by decide +kernel)

/-- Row (2,10), `t = 171450 + 177147z`: buyer `101125713682 + 104485552128z`. -/
def route10r171450 : Chain :=
  ⟨⟨101125713682, 104485552128⟩, 16,
    [⟨⟨53267865643, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1972883890, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2630511883, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨74823449131, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r171450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101125713682 104485552128 :=
  path (face J) hinv route10r171450 (by decide +kernel)

/-- Row (2,10), `t = 171589 + 177147z`: buyer `101207699218 + 104485552128z`. -/
def route10r171589 : Chain :=
  ⟨⟨101207699218, 104485552128⟩, 16,
    [⟨⟨71081401915, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨37442055124, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1480862539, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨18721027666, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r171589_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101207699218 104485552128 :=
  path (face J) hinv route10r171589 (by decide +kernel)

/-- Row (2,10), `t = 171603 + 177147z`: buyer `101215956754 + 104485552128z`. -/
def route10r171603 : Chain :=
  ⟨⟨101215956754, 104485552128⟩, 16,
    [⟨⟨85400963506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39986550811, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨31594311739, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨56167665364, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨37445110228, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r171603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101215956754 104485552128 :=
  path (face J) hinv route10r171603 (by decide +kernel)

/-- Row (2,10), `t = 171645 + 177147z`: buyer `101240729362 + 104485552128z`. -/
def route10r171645 : Chain :=
  ⟨⟨101240729362, 104485552128⟩, 16,
    [⟨⟨85421865394, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13332112507, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨11850766642, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨246890971, 254803968⟩, true, 20, 20⟩,
     ⟨⟨18727137460, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r171645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101240729362 104485552128 :=
  path (face J) hinv route10r171645 (by decide +kernel)

/-- Row (2,10), `t = 171674 + 177147z`: buyer `101257834258 + 104485552128z`. -/
def route10r171674 : Chain :=
  ⟨⟨101257834258, 104485552128⟩, 16,
    [⟨⟨85436297650, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨74921205835, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5926384468, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨74921205844, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r171674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101257834258 104485552128 :=
  path (face J) hinv route10r171674 (by decide +kernel)

/-- Row (2,10), `t = 171749 + 177147z`: buyer `101302071058 + 104485552128z`. -/
def route10r171749 : Chain :=
  ⟨⟨101302071058, 104485552128⟩, 16,
    [⟨⟨74953936882, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22511571346, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r171749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101302071058 104485552128 :=
  path (face J) hinv route10r171749 (by decide +kernel)

/-- Row (2,10), `t = 171767 + 177147z`: buyer `101312687890 + 104485552128z`. -/
def route10r171767 : Chain :=
  ⟨⟨101312687890, 104485552128⟩, 16,
    [⟨⟨85482580402, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18740448082, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨21083004082, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨74961792235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨22513930642, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r171767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101312687890 104485552128 :=
  path (face J) hinv route10r171767 (by decide +kernel)

/-- Row (2,10), `t = 171781 + 177147z`: buyer `101320945426 + 104485552128z`. -/
def route10r171781 : Chain :=
  ⟨⟨101320945426, 104485552128⟩, 16,
    [⟨⟨48087870580, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨47440625563, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨37483951060, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨42169444948, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r171781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101320945426 104485552128 :=
  path (face J) hinv route10r171781 (by decide +kernel)

/-- Row (2,10), `t = 171855 + 177147z`: buyer `101364592402 + 104485552128z`. -/
def route10r171855 : Chain :=
  ⟨⟨101364592402, 104485552128⟩, 16,
    [⟨⟨71191593019, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨75000196171, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1483158187, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨75000196756, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r171855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101364592402 104485552128 :=
  path (face J) hinv route10r171855 (by decide +kernel)

/-- Row (2,10), `t = 171884 + 177147z`: buyer `101381697298 + 104485552128z`. -/
def route10r171884 : Chain :=
  ⟨⟨101381697298, 104485552128⟩, 16,
    [⟨⟨85540807090, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18043763995, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨75012852754, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22529266066, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r171884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101381697298 104485552128 :=
  path (face J) hinv route10r171884 (by decide +kernel)

/-- Row (2,10), `t = 171885 + 177147z`: buyer `101382287122 + 104485552128z`. -/
def route10r171885 : Chain :=
  ⟨⟨101382287122, 104485552128⟩, 16,
    [⟨⟨48116983924, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨84389950315, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨23734673524, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨37506644587, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r171885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101382287122 104485552128 :=
  path (face J) hinv route10r171885 (by decide +kernel)

/-- Row (2,10), `t = 171918 + 177147z`: buyer `101401751314 + 104485552128z`. -/
def route10r171918 : Chain :=
  ⟨⟨101401751314, 104485552128⟩, 16,
    [⟨⟨85557727666, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨84406152178, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9378461332, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨54951922, 56623104⟩, true, 21, 21⟩,
     ⟨⟨18756922708, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r171918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101401751314 104485552128 :=
  path (face J) hinv route10r171918 (by decide +kernel)

/-- Row (2,10), `t = 172091 + 177147z`: buyer `101503790866 + 104485552128z`. -/
def route10r172091 : Chain :=
  ⟨⟨101503790866, 104485552128⟩, 16,
    [⟨⟨9387898804, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9167860, 9437184⟩, true, 20, 20⟩,
     ⟨⟨185649364, 191102976⟩, false, 18, 18⟩,
     ⟨⟨22556397970, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r172091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101503790866 104485552128 :=
  path (face J) hinv route10r172091 (by decide +kernel)

/-- Row (2,10), `t = 172173 + 177147z`: buyer `101552156434 + 104485552128z`. -/
def route10r172173 : Chain :=
  ⟨⟨101552156434, 104485552128⟩, 16,
    [⟨⟨85684631986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨63398511307, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨18784744084, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨63398511316, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r172173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101552156434 104485552128 :=
  path (face J) hinv route10r172173 (by decide +kernel)

/-- Row (2,10), `t = 172269 + 177147z`: buyer `101608779538 + 104485552128z`. -/
def route10r172269 : Chain :=
  ⟨⟨101608779538, 104485552128⟩, 16,
    [⟨⟨75180872107, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r172269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101608779538 104485552128 :=
  path (face J) hinv route10r172269 (by decide +kernel)

/-- Row (2,10), `t = 172330 + 177147z`: buyer `101644758802 + 104485552128z`. -/
def route10r172330 : Chain :=
  ⟨⟨101644758802, 104485552128⟩, 16,
    [⟨⟨37603746676, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3966020155, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2350234162, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨71388362836, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨80311908187, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r172330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101644758802 104485552128 :=
  path (face J) hinv route10r172330 (by decide +kernel)

/-- Row (2,10), `t = 172422 + 177147z`: buyer `101699022610 + 104485552128z`. -/
def route10r172422 : Chain :=
  ⟨⟨101699022610, 104485552128⟩, 16,
    [⟨⟨47617649362, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8928309268, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨37623821716, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r172422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101699022610 104485552128 :=
  path (face J) hinv route10r172422 (by decide +kernel)

/-- Row (2,10), `t = 172566 + 177147z`: buyer `101783957266 + 104485552128z`. -/
def route10r172566 : Chain :=
  ⟨⟨101783957266, 104485552128⟩, 16,
    [⟨⟨85880213938, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13403648692, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨56482864660, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨37655243515, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r172566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101783957266 104485552128 :=
  path (face J) hinv route10r172566 (by decide +kernel)

/-- Row (2,10), `t = 172579 + 177147z`: buyer `101791624978 + 104485552128z`. -/
def route10r172579 : Chain :=
  ⟨⟨101791624978, 104485552128⟩, 16,
    [⟨⟨85886683570, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨75316160404, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21182670091, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨37658080171, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨47661007762, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r172579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101791624978 104485552128 :=
  path (face J) hinv route10r172579 (by decide +kernel)

/-- Row (2,10), `t = 172737 + 177147z`: buyer `101884817170 + 104485552128z`. -/
def route10r172737 : Chain :=
  ⟨⟨101884817170, 104485552128⟩, 16,
    [⟨⟨71556963499, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨838558162, 859963392⟩, false, 17, 17⟩,
     ⟨⟨28269417556, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨18846278452, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r172737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101884817170 104485552128 :=
  path (face J) hinv route10r172737 (by decide +kernel)

/-- Row (2,10), `t = 172815 + 177147z`: buyer `101930823442 + 104485552128z`. -/
def route10r172815 : Chain :=
  ⟨⟨101930823442, 104485552128⟩, 16,
    [⟨⟨86004132274, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨42423274171, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9427394260, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨42423274324, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨71589275371, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨75419154091, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r172815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101930823442 104485552128 :=
  path (face J) hinv route10r172815 (by decide +kernel)

/-- Row (2,10), `t = 173302 + 177147z`: buyer `102218067730 + 104485552128z`. -/
def route10r173302 : Chain :=
  ⟨⟨102218067730, 104485552128⟩, 16,
    [⟨⟨86246494642, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17947754002, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨9453960955, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨80764893019, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r173302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102218067730 104485552128 :=
  path (face J) hinv route10r173302 (by decide +kernel)

/-- Row (2,10), `t = 173333 + 177147z`: buyer `102236352274 + 104485552128z`. -/
def route10r173333 : Chain :=
  ⟨⟨102236352274, 104485552128⟩, 16,
    [⟨⟨37822608244, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3545869483, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨22719189394, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r173333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102236352274 104485552128 :=
  path (face J) hinv route10r173333 (by decide +kernel)

/-- Row (2,10), `t = 173361 + 177147z`: buyer `102252867346 + 104485552128z`. -/
def route10r173361 : Chain :=
  ⟨⟨102252867346, 104485552128⟩, 16,
    [⟨⟨86275856818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9457179508, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3546442315, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨75657436075, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r173361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102252867346 104485552128 :=
  path (face J) hinv route10r173361 (by decide +kernel)

/-- Row (2,10), `t = 173404 + 177147z`: buyer `102278229778 + 104485552128z`. -/
def route10r173404 : Chain :=
  ⟨⟨102278229778, 104485552128⟩, 16,
    [⟨⟨75676201867, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨26937476155, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r173404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102278229778 104485552128 :=
  path (face J) hinv route10r173404 (by decide +kernel)

/-- Row (2,10), `t = 173611 + 177147z`: buyer `102400323346 + 104485552128z`. -/
def route10r173611 : Chain :=
  ⟨⟨102400323346, 104485552128⟩, 16,
    [⟨⟨71919019963, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1685602027, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨28412452315, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨75766539547, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r173611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102400323346 104485552128 :=
  path (face J) hinv route10r173611 (by decide +kernel)

/-- Row (2,10), `t = 173671 + 177147z`: buyer `102435712786 + 104485552128z`. -/
def route10r173671 : Chain :=
  ⟨⟨102435712786, 104485552128⟩, 16,
    [⟨⟨86430132658, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21607533163, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨75792724372, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨28422271666, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨95925166795, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r173671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102435712786 104485552128 :=
  path (face J) hinv route10r173671 (by decide +kernel)

/-- Row (2,10), `t = 173812 + 177147z`: buyer `102518877970 + 104485552128z`. -/
def route10r173812 : Chain :=
  ⟨⟨102518877970, 104485552128⟩, 16,
    [⟨⟨86500303282, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨75854258731, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨75854258740, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r173812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102518877970 104485552128 :=
  path (face J) hinv route10r173812 (by decide +kernel)

/-- Row (2,10), `t = 173829 + 177147z`: buyer `102528904978 + 104485552128z`. -/
def route10r173829 : Chain :=
  ⟨⟨102528904978, 104485552128⟩, 16,
    [⟨⟨85344387499, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2370677419, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨9482709682, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18965419444, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r173829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102528904978 104485552128 :=
  path (face J) hinv route10r173829 (by decide +kernel)

/-- Row (2,10), `t = 173977 + 177147z`: buyer `102616198930 + 104485552128z`. -/
def route10r173977 : Chain :=
  ⟨⟨102616198930, 104485552128⟩, 16,
    [⟨⟨86582417842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5338565650, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨37963133515, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r173977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102616198930 104485552128 :=
  path (face J) hinv route10r173977 (by decide +kernel)

/-- Row (2,10), `t = 174007 + 177147z`: buyer `102633893650 + 104485552128z`. -/
def route10r174007 : Chain :=
  ⟨⟨102633893650, 104485552128⟩, 16,
    [⟨⟨86597347762, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18984839860, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨30410042644, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨7119314875, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨85431779380, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r174007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102633893650 104485552128 :=
  path (face J) hinv route10r174007 (by decide +kernel)

/-- Row (2,10), `t = 174023 + 177147z`: buyer `102643330834 + 104485552128z`. -/
def route10r174023 : Chain :=
  ⟨⟨102643330834, 104485552128⟩, 16,
    [⟨⟨91238516299, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨40550451634, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨15206419378, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨37973171035, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r174023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102643330834 104485552128 :=
  path (face J) hinv route10r174023 (by decide +kernel)

/-- Row (2,10), `t = 174085 + 177147z`: buyer `102679899922 + 104485552128z`. -/
def route10r174085 : Chain :=
  ⟨⟨102679899922, 104485552128⟩, 16,
    [⟨⟨86636165554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨75973399723, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18993349972, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨70425172, 71663616⟩, false, 15, 15⟩,
     ⟨⟨75973399732, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r174085_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102679899922 104485552128 :=
  path (face J) hinv route10r174085 (by decide +kernel)

/-- Row (2,10), `t = 174404 + 177147z`: buyer `102868053778 + 104485552128z`. -/
def route10r174404 : Chain :=
  ⟨⟨102868053778, 104485552128⟩, 16,
    [⟨⟨76112615764, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16055005204, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨594629803, 603979776⟩, false, 26, 26⟩,
     ⟨⟨22859567506, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r174404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102868053778 104485552128 :=
  path (face J) hinv route10r174404 (by decide +kernel)

/-- Row (2,10), `t = 174411 + 177147z`: buyer `102872182546 + 104485552128z`. -/
def route10r174411 : Chain :=
  ⟨⟨102872182546, 104485552128⟩, 16,
    [⟨⟨86798404018, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨57086752987, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨9514458802, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2378614708, 2415919104⟩, false, 28, 28⟩], 16⟩

theorem row10r174411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102872182546 104485552128 :=
  path (face J) hinv route10r174411 (by decide +kernel)

/-- Row (2,10), `t = 174575 + 177147z`: buyer `102968913682 + 104485552128z`. -/
def route10r174575 : Chain :=
  ⟨⟨102968913682, 104485552128⟩, 16,
    [⟨⟨48870011764, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨38093621266, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10169769259, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨40679077042, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨22881980818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r174575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102968913682 104485552128 :=
  path (face J) hinv route10r174575 (by decide +kernel)

/-- Row (2,10), `t = 174716 + 177147z`: buyer `103052078866 + 104485552128z`. -/
def route10r174716 : Chain :=
  ⟨⟨103052078866, 104485552128⟩, 16,
    [⟨⟨91601847883, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨9531097003, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨26505163, 26873856⟩, true, 12, 12⟩,
     ⟨⟨318061972, 322486272⟩, false, 14, 14⟩,
     ⟨⟨96502358260, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r174716_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103052078866 104485552128 :=
  path (face J) hinv route10r174716 (by decide +kernel)

/-- Row (2,10), `t = 174976 + 177147z`: buyer `103205433106 + 104485552128z`. -/
def route10r174976 : Chain :=
  ⟨⟨103205433106, 104485552128⟩, 16,
    [⟨⟨76362244507, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r174976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103205433106 104485552128 :=
  path (face J) hinv route10r174976 (by decide +kernel)

/-- Row (2,10), `t = 175032 + 177147z`: buyer `103238463250 + 104485552128z`. -/
def route10r175032 : Chain :=
  ⟨⟨103238463250, 104485552128⟩, 16,
    [⟨⟨81571131451, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨18126918100, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4774167730, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨38193341842, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r175032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103238463250 104485552128 :=
  path (face J) hinv route10r175032 (by decide +kernel)

/-- Row (2,10), `t = 175043 + 177147z`: buyer `103244951314 + 104485552128z`. -/
def route10r175043 : Chain :=
  ⟨⟨103244951314, 104485552128⟩, 16,
    [⟨⟨49001021812, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨19097871058, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4532014324, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨22943322514, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r175043_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103244951314 104485552128 :=
  path (face J) hinv route10r175043 (by decide +kernel)

/-- Row (2,10), `t = 175292 + 177147z`: buyer `103391817490 + 104485552128z`. -/
def route10r175292 : Chain :=
  ⟨⟨103391817490, 104485552128⟩, 16,
    [⟨⟨91903837771, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨212740363, 214990848⟩, true, 15, 15⟩,
     ⟨⟨14343778324, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨76500151444, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨54461533492, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r175292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103391817490 104485552128 :=
  path (face J) hinv route10r175292 (by decide +kernel)

/-- Row (2,10), `t = 175344 + 177147z`: buyer `103422488338 + 104485552128z`. -/
def route10r175344 : Chain :=
  ⟨⟨103422488338, 104485552128⟩, 16,
    [⟨⟨20429133499, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨43044100210, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨76522844818, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r175344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103422488338 104485552128 :=
  path (face J) hinv route10r175344 (by decide +kernel)

/-- Row (2,10), `t = 175473 + 177147z`: buyer `103498575634 + 104485552128z`. -/
def route10r175473 : Chain :=
  ⟨⟨103498575634, 104485552128⟩, 16,
    [⟨⟨87326923186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨76579142203, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32306826034, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨897411826, 905969664⟩, false, 25, 25⟩,
     ⟨⟨32306825620, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r175473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103498575634 104485552128 :=
  path (face J) hinv route10r175473 (by decide +kernel)

/-- Row (2,10), `t = 175500 + 177147z`: buyer `103514500882 + 104485552128z`. -/
def route10r175500 : Chain :=
  ⟨⟨103514500882, 104485552128⟩, 16,
    [⟨⟨72701542459, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨38295462196, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨43082396308, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨19147731346, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r175500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103514500882 104485552128 :=
  path (face J) hinv route10r175500 (by decide +kernel)

/-- Row (2,10), `t = 175531 + 177147z`: buyer `103532785426 + 104485552128z`. -/
def route10r175531 : Chain :=
  ⟨⟨103532785426, 104485552128⟩, 16,
    [⟨⟨87355787698, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27267894100, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2393889202, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨598472299, 603979776⟩, false, 26, 26⟩,
     ⟨⟨86180010994, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r175531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103532785426 104485552128 :=
  path (face J) hinv route10r175531 (by decide +kernel)

/-- Row (2,10), `t = 175593 + 177147z`: buyer `103569354514 + 104485552128z`. -/
def route10r175593 : Chain :=
  ⟨⟨103569354514, 104485552128⟩, 16,
    [⟨⟨87386642866, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨30687216148, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨21552612715, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨38315755531, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨57473633908, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r175593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103569354514 104485552128 :=
  path (face J) hinv route10r175593 (by decide +kernel)

/-- Row (2,10), `t = 175726 + 177147z`: buyer `103647801106 + 104485552128z`. -/
def route10r175726 : Chain :=
  ⟨⟨103647801106, 104485552128⟩, 16,
    [⟨⟨87452832178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨48530108971, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨16176702898, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨20473639723, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨76689554923, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r175726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103647801106 104485552128 :=
  path (face J) hinv route10r175726 (by decide +kernel)

/-- Row (2,10), `t = 175795 + 177147z`: buyer `103688498962 + 104485552128z`. -/
def route10r175795 : Chain :=
  ⟨⟨103688498962, 104485552128⟩, 16,
    [⟨⟨76719667483, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r175795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103688498962 104485552128 :=
  path (face J) hinv route10r175795 (by decide +kernel)

/-- Row (2,10), `t = 175950 + 177147z`: buyer `103779921682 + 104485552128z`. -/
def route10r175950 : Chain :=
  ⟨⟨103779921682, 104485552128⟩, 16,
    [⟨⟨87564308914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨76787311627, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨76787311636, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r175950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103779921682 104485552128 :=
  path (face J) hinv route10r175950 (by decide +kernel)

/-- Row (2,10), `t = 176204 + 177147z`: buyer `103929736978 + 104485552128z`. -/
def route10r176204 : Chain :=
  ⟨⟨103929736978, 104485552128⟩, 16,
    [⟨⟨49326027508, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨38449080379, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23095497106, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r176204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103929736978 104485552128 :=
  path (face J) hinv route10r176204 (by decide +kernel)

/-- Row (2,10), `t = 176397 + 177147z`: buyer `104043573010 + 104485552128z`. -/
def route10r176397 : Chain :=
  ⟨⟨104043573010, 104485552128⟩, 16,
    [⟨⟨20551816891, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨16238472562, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨36536563378, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨38491194322, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r176397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104043573010 104485552128 :=
  path (face J) hinv route10r176397 (by decide +kernel)

/-- Row (2,10), `t = 176436 + 177147z`: buyer `104066576146 + 104485552128z`. -/
def route10r176436 : Chain :=
  ⟨⟨104066576146, 104485552128⟩, 16,
    [⟨⟨87806173618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28874778292, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9624926098, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r176436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104066576146 104485552128 :=
  path (face J) hinv route10r176436 (by decide +kernel)

/-- Row (2,10), `t = 176464 + 177147z`: buyer `104083091218 + 104485552128z`. -/
def route10r176464 : Chain :=
  ⟨⟨104083091218, 104485552128⟩, 16,
    [⟨⟨87820108210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19252907092, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9626453812, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨18275220244, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨101643643, 102036672⟩, true, 6, 6⟩,
     ⟨⟨36550440811, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r176464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104083091218 104485552128 :=
  path (face J) hinv route10r176464 (by decide +kernel)

/-- Row (2,10), `t = 176497 + 177147z`: buyer `104102555410 + 104485552128z`. -/
def route10r176497 : Chain :=
  ⟨⟨104102555410, 104485552128⟩, 16,
    [⟨⟨87836531122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19256507506, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨86654283787, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r176497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104102555410 104485552128 :=
  path (face J) hinv route10r176497 (by decide +kernel)

/-- Row (2,10), `t = 176571 + 177147z`: buyer `104146202386 + 104485552128z`. -/
def route10r176571 : Chain :=
  ⟨⟨104146202386, 104485552128⟩, 16,
    [⟨⟨82288357435, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨73145206612, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨14448435796, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨77058324658, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8127245179, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r176571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104146202386 104485552128 :=
  path (face J) hinv route10r176571 (by decide +kernel)

/-- Row (2,10), `t = 176670 + 177147z`: buyer `104204594962 + 104485552128z`. -/
def route10r176670 : Chain :=
  ⟨⟨104204594962, 104485552128⟩, 16,
    [⟨⟨54889663186, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨602355691, 603979776⟩, false, 26, 26⟩,
     ⟨⟨7228268443, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨10291811860, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨38550764818, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r176670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104204594962 104485552128 :=
  path (face J) hinv route10r176670 (by decide +kernel)

/-- Row (2,10), `t = 176726 + 177147z`: buyer `104237625106 + 104485552128z`. -/
def route10r176726 : Chain :=
  ⟨⟨104237625106, 104485552128⟩, 16,
    [⟨⟨77125968811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23163916690, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r176726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104237625106 104485552128 :=
  path (face J) hinv route10r176726 (by decide +kernel)

/-- Row (2,10), `t = 176750 + 177147z`: buyer `104251780882 + 104485552128z`. -/
def route10r176750 : Chain :=
  ⟨⟨104251780882, 104485552128⟩, 16,
    [⟨⟨92668249675, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨14463082891, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1205256907, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨38568221362, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨54914518324, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r176750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104251780882 104485552128 :=
  path (face J) hinv route10r176750 (by decide +kernel)

/-- Row (2,10), `t = 176848 + 177147z`: buyer `104309583634 + 104485552128z`. -/
def route10r176848 : Chain :=
  ⟨⟨104309583634, 104485552128⟩, 16,
    [⟨⟨88011211186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38589605650, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨32559979771, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r176848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104309583634 104485552128 :=
  path (face J) hinv route10r176848 (by decide +kernel)

/-- Row (2,10), `t = 176888 + 177147z`: buyer `104333176594 + 104485552128z`. -/
def route10r176888 : Chain :=
  ⟨⟨104333176594, 104485552128⟩, 16,
    [⟨⟨88031117746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨97702032754, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2898143794, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨38598333931, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨23185150354, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r176888_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104333176594 104485552128 :=
  path (face J) hinv route10r176888 (by decide +kernel)

/-- Row (2,10), `t = 176933 + 177147z`: buyer `104359718674 + 104485552128z`. -/
def route10r176933 : Chain :=
  ⟨⟨104359718674, 104485552128⟩, 16,
    [⟨⟨88053512626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨77216306482, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨23191048594, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r176933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104359718674 104485552128 :=
  path (face J) hinv route10r176933 (by decide +kernel)

/-- Row (2,10), `t = 176939 + 177147z`: buyer `104363257618 + 104485552128z`. -/
def route10r176939 : Chain :=
  ⟨⟨104363257618, 104485552128⟩, 16,
    [⟨⟨92767340107, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨97730202187, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨77218924978, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨19304731243, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r176939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104363257618 104485552128 :=
  path (face J) hinv route10r176939 (by decide +kernel)

/-- Row (2,10), `t = 176958 + 177147z`: buyer `104374464274 + 104485552128z`. -/
def route10r176958 : Chain :=
  ⟨⟨104374464274, 104485552128⟩, 16,
    [⟨⟨73305522235, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7240051531, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨9653402107, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨57920412628, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r176958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104374464274 104485552128 :=
  path (face J) hinv route10r176958 (by decide +kernel)

/-- Row (2,10), `t = 176982 + 177147z`: buyer `104388620050 + 104485552128z`. -/
def route10r176982 : Chain :=
  ⟨⟨104388620050, 104485552128⟩, 16,
    [⟨⟨61859922994, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨21723100363, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨169711723, 169869312⟩, false, 21, 21⟩,
     ⟨⟨77237690770, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r176982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104388620050 104485552128 :=
  path (face J) hinv route10r176982 (by decide +kernel)

/-- Row (2,10), `t = 177023 + 177147z`: buyer `104412802834 + 104485552128z`. -/
def route10r177023 : Chain :=
  ⟨⟨104412802834, 104485552128⟩, 16,
    [⟨⟨49555295092, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨38627791867, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6111037387, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2716016626, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨38627791435, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23202845074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r177023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104412802834 104485552128 :=
  path (face J) hinv route10r177023 (by decide +kernel)

/-- Row (2,10), `t = 177131 + 177147z`: buyer `104476503826 + 104485552128z`. -/
def route10r177131 : Chain :=
  ⟨⟨104476503826, 104485552128⟩, 16,
    [⟨⟨77302716436, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7739000308, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨32612083570, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨19325679058, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨23217000850, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r177131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104476503826 104485552128 :=
  path (face J) hinv route10r177131 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row10B
