import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,10) part A: 990 of 1979 new classes

Formalizes part A of the 1979 new exact face-price Bottom-helper
paths of n-2a6741386f on row (2,10) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 990 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 5668 mod-59049
classes, whose 17004 lifts are excluded; parents 3649, 6897, 8548, 16175, 23091, 30013, 32502, 35316, 37969, 51239, 57495, 58790, 58860 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row10A
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,10), `t = 2 + 177147z`: buyer `1568530 + 104485552128z`. -/
def route10r2 : Chain :=
  ⟨⟨1568530, 104485552128⟩, 16,
    [⟨⟨1323442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨580276, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11467, 764411904⟩, false, 20, 20⟩,
     ⟨⟨348562, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r2_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1568530 104485552128 :=
  path (face J) hinv route10r2 (by decide +kernel)

/-- Row (2,10), `t = 69 + 177147z`: buyer `41086738 + 104485552128z`. -/
def route10r69 : Chain :=
  ⟨⟨41086738, 104485552128⟩, 16,
    [⟨⟨32463595, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨5700052, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6412564, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨15200146, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r69_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41086738 104485552128 :=
  path (face J) hinv route10r69 (by decide +kernel)

/-- Row (2,10), `t = 119 + 177147z`: buyer `70577938 + 104485552128z`. -/
def route10r119 : Chain :=
  ⟨⟨70577938, 104485552128⟩, 16,
    [⟨⟨59550130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨52220980, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8261524, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨15683986, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 70577938 104485552128 :=
  path (face J) hinv route10r119 (by decide +kernel)

/-- Row (2,10), `t = 367 + 177147z`: buyer `216854290 + 104485552128z`. -/
def route10r367 : Chain :=
  ⟨⟨216854290, 104485552128⟩, 16,
    [⟨⟨101535796, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨80225803, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨33845266, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 216854290 104485552128 :=
  path (face J) hinv route10r367 (by decide +kernel)

/-- Row (2,10), `t = 381 + 177147z`: buyer `225111826 + 104485552128z`. -/
def route10r381 : Chain :=
  ⟨⟨225111826, 104485552128⟩, 16,
    [⟨⟨189938098, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨62460532, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨166561426, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 225111826 104485552128 :=
  path (face J) hinv route10r381 (by decide +kernel)

/-- Row (2,10), `t = 434 + 177147z`: buyer `256372498 + 104485552128z`. -/
def route10r434 : Chain :=
  ⟨⟨256372498, 104485552128⟩, 16,
    [⟨⟨94845682, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨106701499, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨56971666, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 256372498 104485552128 :=
  path (face J) hinv route10r434 (by decide +kernel)

/-- Row (2,10), `t = 533 + 177147z`: buyer `314765074 + 104485552128z`. -/
def route10r533 : Chain :=
  ⟨⟨314765074, 104485552128⟩, 16,
    [⟨⟨149390452, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨232896331, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨767602, 254803968⟩, false, 20, 20⟩,
     ⟨⟨69947794, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 314765074 104485552128 :=
  path (face J) hinv route10r533 (by decide +kernel)

/-- Row (2,10), `t = 551 + 177147z`: buyer `325381906 + 104485552128z`. -/
def route10r551 : Chain :=
  ⟨⟨325381906, 104485552128⟩, 16,
    [⟨⟨120375892, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12695860, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨317755, 102036672⟩, true, 6, 6⟩,
     ⟨⟨72307090, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325381906 104485552128 :=
  path (face J) hinv route10r551 (by decide +kernel)

/-- Row (2,10), `t = 605 + 177147z`: buyer `357232402 + 104485552128z`. -/
def route10r605 : Chain :=
  ⟨⟨357232402, 104485552128⟩, 16,
    [⟨⟨264318139, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨79384978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 357232402 104485552128 :=
  path (face J) hinv route10r605 (by decide +kernel)

/-- Row (2,10), `t = 717 + 177147z`: buyer `423292690 + 104485552128z`. -/
def route10r717 : Chain :=
  ⟨⟨423292690, 104485552128⟩, 16,
    [⟨⟨334453483, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨264259540, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨313196491, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 423292690 104485552128 :=
  path (face J) hinv route10r717 (by decide +kernel)

/-- Row (2,10), `t = 803 + 177147z`: buyer `474017554 + 104485552128z`. -/
def route10r803 : Chain :=
  ⟨⟨474017554, 104485552128⟩, 16,
    [⟨⟨350728084, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨295926706, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨105337234, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 474017554 104485552128 :=
  path (face J) hinv route10r803 (by decide +kernel)

/-- Row (2,10), `t = 1289 + 177147z`: buyer `760672018 + 104485552128z`. -/
def route10r1289 : Chain :=
  ⟨⟨760672018, 104485552128⟩, 16,
    [⟨⟨562825234, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨169038226, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r1289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 760672018 104485552128 :=
  path (face J) hinv route10r1289 (by decide +kernel)

/-- Row (2,10), `t = 1317 + 177147z`: buyer `777187090 + 104485552128z`. -/
def route10r1317 : Chain :=
  ⟨⟨777187090, 104485552128⟩, 16,
    [⟨⟨655751602, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨143761204, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3369403, 452984832⟩, false, 24, 24⟩,
     ⟨⟨215641810, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r1317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 777187090 104485552128 :=
  path (face J) hinv route10r1317 (by decide +kernel)

/-- Row (2,10), `t = 1348 + 177147z`: buyer `795471634 + 104485552128z`. -/
def route10r1348 : Chain :=
  ⟨⟨795471634, 104485552128⟩, 16,
    [⟨⟨671179186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨662145355, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨62076043, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨441430228, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨73571707, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r1348_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 795471634 104485552128 :=
  path (face J) hinv route10r1348 (by decide +kernel)

/-- Row (2,10), `t = 1424 + 177147z`: buyer `840298258 + 104485552128z`. -/
def route10r1424 : Chain :=
  ⟨⟨840298258, 104485552128⟩, 16,
    [⟨⟨621741115, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨49180690, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨39388978, 4897760256⟩, true, 10, 10⟩,
     ⟨⟨349729291, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨186732946, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r1424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 840298258 104485552128 :=
  path (face J) hinv route10r1424 (by decide +kernel)

/-- Row (2,10), `t = 1523 + 177147z`: buyer `898690834 + 104485552128z`. -/
def route10r1523 : Chain :=
  ⟨⟨898690834, 104485552128⟩, 16,
    [⟨⟨332473042, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨66569716, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨11847979, 1377495072⟩, false, 5, 5⟩,
     ⟨⟨841572658, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨199709074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r1523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 898690834 104485552128 :=
  path (face J) hinv route10r1523 (by decide +kernel)

/-- Row (2,10), `t = 1554 + 177147z`: buyer `916975378 + 104485552128z`. -/
def route10r1554 : Chain :=
  ⟨⟨916975378, 104485552128⟩, 16,
    [⟨⟨339237460, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨678474964, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨60376978, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨271696402, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨483015835, 55037657088⟩, true, 23, 23⟩], 16⟩

theorem row10r1554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 916975378 104485552128 :=
  path (face J) hinv route10r1554 (by decide +kernel)

/-- Row (2,10), `t = 1582 + 177147z`: buyer `933490450 + 104485552128z`. -/
def route10r1582 : Chain :=
  ⟨⟨933490450, 104485552128⟩, 16,
    [⟨⟨787632562, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨437080114, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨690694507, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r1582_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 933490450 104485552128 :=
  path (face J) hinv route10r1582 (by decide +kernel)

/-- Row (2,10), `t = 1611 + 177147z`: buyer `950595346 + 104485552128z`. -/
def route10r1611 : Chain :=
  ⟨⟨950595346, 104485552128⟩, 16,
    [⟨⟨802064818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨667633483, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨148363003, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨175837627, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r1611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 950595346 104485552128 :=
  path (face J) hinv route10r1611 (by decide +kernel)

/-- Row (2,10), `t = 1757 + 177147z`: buyer `1036709650 + 104485552128z`. -/
def route10r1757 : Chain :=
  ⟨⟨1036709650, 104485552128⟩, 16,
    [⟨⟨874723762, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨184512043, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨767066932, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨647212978, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨383530123, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨575299540, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨230379922, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r1757_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1036709650 104485552128 :=
  path (face J) hinv route10r1757 (by decide +kernel)

/-- Row (2,10), `t = 2097 + 177147z`: buyer `1237249810 + 104485552128z`. -/
def route10r2097 : Chain :=
  ⟨⟨1237249810, 104485552128⟩, 16,
    [⟨⟨977580091, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨457723828, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨85823218, 7247757312⟩, false, 28, 28⟩], 16⟩

theorem row10r2097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1237249810 104485552128 :=
  path (face J) hinv route10r2097 (by decide +kernel)

/-- Row (2,10), `t = 2201 + 177147z`: buyer `1298591506 + 104485552128z`. -/
def route10r2201 : Chain :=
  ⟨⟨1298591506, 104485552128⟩, 16,
    [⟨⟨1095686578, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨360313012, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨480417355, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨540469522, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r2201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1298591506 104485552128 :=
  path (face J) hinv route10r2201 (by decide +kernel)

/-- Row (2,10), `t = 2292 + 177147z`: buyer `1352265490 + 104485552128z`. -/
def route10r2292 : Chain :=
  ⟨⟨1352265490, 104485552128⟩, 16,
    [⟨⟨801342514, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨79144939, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1000548370, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r2292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1352265490 104485552128 :=
  path (face J) hinv route10r2292 (by decide +kernel)

/-- Row (2,10), `t = 2401 + 177147z`: buyer `1416556306 + 104485552128z`. -/
def route10r2401 : Chain :=
  ⟨⟨1416556306, 104485552128⟩, 16,
    [⟨⟨672310900, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨373084786, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1048117483, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r2401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1416556306 104485552128 :=
  path (face J) hinv route10r2401 (by decide +kernel)

/-- Row (2,10), `t = 2421 + 177147z`: buyer `1428352786 + 104485552128z`. -/
def route10r2421 : Chain :=
  ⟨⟨1428352786, 104485552128⟩, 16,
    [⟨⟨1128575035, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1056845755, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨891713611, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r2421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1428352786 104485552128 :=
  path (face J) hinv route10r2421 (by decide +kernel)

/-- Row (2,10), `t = 2554 + 177147z`: buyer `1506799378 + 104485552128z`. -/
def route10r2554 : Chain :=
  ⟨⟨1506799378, 104485552128⟩, 16,
    [⟨⟨705515572, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨940687435, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨99213076, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨557444404, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r2554_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1506799378 104485552128 :=
  path (face J) hinv route10r2554 (by decide +kernel)

/-- Row (2,10), `t = 2674 + 177147z`: buyer `1577578258 + 104485552128z`. -/
def route10r2674 : Chain :=
  ⟨⟨1577578258, 104485552128⟩, 16,
    [⟨⟨1331081650, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨328291444, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨437721931, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨77905099, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨437721778, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1167258475, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r2674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1577578258 104485552128 :=
  path (face J) hinv route10r2674 (by decide +kernel)

/-- Row (2,10), `t = 2738 + 177147z`: buyer `1615326994 + 104485552128z`. -/
def route10r2738 : Chain :=
  ⟨⟨1615326994, 104485552128⟩, 16,
    [⟨⟨597594484, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨149398516, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨358961554, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r2738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1615326994 104485552128 :=
  path (face J) hinv route10r2738 (by decide +kernel)

/-- Row (2,10), `t = 2810 + 177147z`: buyer `1657794322 + 104485552128z`. -/
def route10r2810 : Chain :=
  ⟨⟨1657794322, 104485552128⟩, 16,
    [⟨⟨1398763954, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨919958068, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨38331604, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨19165780, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨368398738, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r2810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1657794322 104485552128 :=
  path (face J) hinv route10r2810 (by decide +kernel)

/-- Row (2,10), `t = 2852 + 177147z`: buyer `1682566930 + 104485552128z`. -/
def route10r2852 : Chain :=
  ⟨⟨1682566930, 104485552128⟩, 16,
    [⟨⟨466852555, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨466852564, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨75979, 4718592⟩, true, 19, 19⟩,
     ⟨⟨1244940148, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r2852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1682566930 104485552128 :=
  path (face J) hinv route10r2852 (by decide +kernel)

/-- Row (2,10), `t = 2977 + 177147z`: buyer `1756294930 + 104485552128z`. -/
def route10r2977 : Chain :=
  ⟨⟨1756294930, 104485552128⟩, 16,
    [⟨⟨1481873842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨649745938, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨60913675, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨730964251, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨822334708, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r2977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1756294930 104485552128 :=
  path (face J) hinv route10r2977 (by decide +kernel)

/-- Row (2,10), `t = 3063 + 177147z`: buyer `1807019794 + 104485552128z`. -/
def route10r3063 : Chain :=
  ⟨⟨1807019794, 104485552128⟩, 16,
    [⟨⟨1524672946, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨535413268, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨668511739, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r3063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1807019794 104485552128 :=
  path (face J) hinv route10r3063 (by decide +kernel)

/-- Row (2,10), `t = 3244 + 177147z`: buyer `1913777938 + 104485552128z`. -/
def route10r3244 : Chain :=
  ⟨⟨1913777938, 104485552128⟩, 16,
    [⟨⟨1614750130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨504040276, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨224017876, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨708007195, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r3244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1913777938 104485552128 :=
  path (face J) hinv route10r3244 (by decide +kernel)

/-- Row (2,10), `t = 3373 + 177147z`: buyer `1989865234 + 104485552128z`. -/
def route10r3373 : Chain :=
  ⟨⟨1989865234, 104485552128⟩, 16,
    [⟨⟨944408692, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨524079730, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1943227, 102036672⟩, false, 6, 6⟩,
     ⟨⟨276058324, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨736155892, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r3373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1989865234 104485552128 :=
  path (face J) hinv route10r3373 (by decide +kernel)

/-- Row (2,10), `t = 3447 + 177147z`: buyer `2033512210 + 104485552128z`. -/
def route10r3447 : Chain :=
  ⟨⟨2033512210, 104485552128⟩, 16,
    [⟨⟨1715775922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨634755826, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨714100402, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8368363, 429981696⟩, false, 16, 16⟩,
     ⟨⟨1504606411, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r3447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2033512210 104485552128 :=
  path (face J) hinv route10r3447 (by decide +kernel)

/-- Row (2,10), `t = 3532 + 177147z`: buyer `2083647250 + 104485552128z`. -/
def route10r3532 : Chain :=
  ⟨⟨2083647250, 104485552128⟩, 16,
    [⟨⟨192712699, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨48178171, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨48178162, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1734414292, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r3532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2083647250 104485552128 :=
  path (face J) hinv route10r3532 (by decide +kernel)

/-- Row (2,10), `t = 3646 + 177147z`: buyer `2150887186 + 104485552128z`. -/
def route10r3646 : Chain :=
  ⟨⟨2150887186, 104485552128⟩, 16,
    [⟨⟨1814811058, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1342788274, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨106216660, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3496843, 169869312⟩, true, 21, 21⟩,
     ⟨⟨795726388, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r3646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2150887186 104485552128 :=
  path (face J) hinv route10r3646 (by decide +kernel)

/-- Row (2,10), `t = 3649 + 177147z`: buyer `2152656658 + 104485552128z`. -/
def route10r3649 : Chain :=
  ⟨⟨2152656658, 104485552128⟩, 16,
    [⟨⟨1816304050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨796381003, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨31497490, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨251979922, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1511879572, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r3649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2152656658 104485552128 :=
  path (face J) hinv route10r3649 (by decide +kernel)

/-- Row (2,10), `t = 3680 + 177147z`: buyer `2170941202 + 104485552128z`. -/
def route10r3680 : Chain :=
  ⟨⟨2170941202, 104485552128⟩, 16,
    [⟨⟨1929725515, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨857655730, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨305288596, 14693280768⟩, false, 10, 10⟩,
     ⟨⟨803145394, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨200786356, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r3680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2170941202 104485552128 :=
  path (face J) hinv route10r3680 (by decide +kernel)

/-- Row (2,10), `t = 3809 + 177147z`: buyer `2247028498 + 104485552128z`. -/
def route10r3809 : Chain :=
  ⟨⟨2247028498, 104485552128⟩, 16,
    [⟨⟨1662588244, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2435284, 113246208⟩, false, 22, 22⟩,
     ⟨⟨9246484, 429981696⟩, true, 16, 16⟩,
     ⟨⟨29225179, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨499339666, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r3809_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2247028498 104485552128 :=
  path (face J) hinv route10r3809 (by decide +kernel)

/-- Row (2,10), `t = 3881 + 177147z`: buyer `2289495826 + 104485552128z`. -/
def route10r3881 : Chain :=
  ⟨⟨2289495826, 104485552128⟩, 16,
    [⟨⟨1086616180, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨1694010034, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨100499131, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨508776850, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r3881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2289495826 104485552128 :=
  path (face J) hinv route10r3881 (by decide +kernel)

/-- Row (2,10), `t = 3919 + 177147z`: buyer `2311909138 + 104485552128z`. -/
def route10r3919 : Chain :=
  ⟨⟨2311909138, 104485552128⟩, 16,
    [⟨⟨1623727675, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨25370740, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1217795860, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨855296884, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r3919_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2311909138 104485552128 :=
  path (face J) hinv route10r3919 (by decide +kernel)

/-- Row (2,10), `t = 3980 + 177147z`: buyer `2347888402 + 104485552128z`. -/
def route10r3980 : Chain :=
  ⟨⟨2347888402, 104485552128⟩, 16,
    [⟨⟨868607506, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25765579, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨1465775506, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨183221803, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨521752978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r3980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2347888402 104485552128 :=
  path (face J) hinv route10r3980 (by decide +kernel)

/-- Row (2,10), `t = 4033 + 177147z`: buyer `2379149074 + 104485552128z`. -/
def route10r4033 : Chain :=
  ⟨⟨2379149074, 104485552128⟩, 16,
    [⟨⟨1760344948, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨660129355, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨626607163, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r4033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2379149074 104485552128 :=
  path (face J) hinv route10r4033 (by decide +kernel)

/-- Row (2,10), `t = 4078 + 177147z`: buyer `2405691154 + 104485552128z`. -/
def route10r4078 : Chain :=
  ⟨⟨2405691154, 104485552128⟩, 16,
    [⟨⟨2029801906, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2002481515, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨222497938, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨750930580, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2002481524, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r4078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2405691154 104485552128 :=
  path (face J) hinv route10r4078 (by decide +kernel)

/-- Row (2,10), `t = 4192 + 177147z`: buyer `2472931090 + 104485552128z`. -/
def route10r4192 : Chain :=
  ⟨⟨2472931090, 104485552128⟩, 16,
    [⟨⟨1157879026, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2414971, 102036672⟩, false, 6, 6⟩,
     ⟨⟨57179188, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨914867380, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r4192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2472931090 104485552128 :=
  path (face J) hinv route10r4192 (by decide +kernel)

/-- Row (2,10), `t = 4345 + 177147z`: buyer `2563174162 + 104485552128z`. -/
def route10r4345 : Chain :=
  ⟨⟨2563174162, 104485552128⟩, 16,
    [⟨⟨1216506484, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨675074674, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨237063259, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨948253042, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r4345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2563174162 104485552128 :=
  path (face J) hinv route10r4345 (by decide +kernel)

/-- Row (2,10), `t = 4551 + 177147z`: buyer `2684677906 + 104485552128z`. -/
def route10r4551 : Chain :=
  ⟨⟨2684677906, 104485552128⟩, 16,
    [⟨⟨2265196978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨993203668, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨248300884, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1117354132, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r4551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2684677906 104485552128 :=
  path (face J) hinv route10r4551 (by decide +kernel)

/-- Row (2,10), `t = 4565 + 177147z`: buyer `2692935442 + 104485552128z`. -/
def route10r4565 : Chain :=
  ⟨⟨2692935442, 104485552128⟩, 16,
    [⟨⟨1992517138, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨598430098, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r4565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2692935442 104485552128 :=
  path (face J) hinv route10r4565 (by decide +kernel)

/-- Row (2,10), `t = 4706 + 177147z`: buyer `2776100626 + 104485552128z`. -/
def route10r4706 : Chain :=
  ⟨⟨2776100626, 104485552128⟩, 16,
    [⟨⟨2467645003, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨1155403540, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2054051506, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1462308148, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r4706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2776100626 104485552128 :=
  path (face J) hinv route10r4706 (by decide +kernel)

/-- Row (2,10), `t = 4741 + 177147z`: buyer `2796744466 + 104485552128z`. -/
def route10r4741 : Chain :=
  ⟨⟨2796744466, 104485552128⟩, 16,
    [⟨⟨2359753138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1034662987, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨775997236, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1309495339, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2209773403, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r4741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2796744466 104485552128 :=
  path (face J) hinv route10r4741 (by decide +kernel)

/-- Row (2,10), `t = 4792 + 177147z`: buyer `2826825490 + 104485552128z`. -/
def route10r4792 : Chain :=
  ⟨⟨2826825490, 104485552128⟩, 16,
    [⟨⟨2385134002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨522895771, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨496342450, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1764773236, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r4792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2826825490 104485552128 :=
  path (face J) hinv route10r4792 (by decide +kernel)

/-- Row (2,10), `t = 4799 + 177147z`: buyer `2830954258 + 104485552128z`. -/
def route10r4799 : Chain :=
  ⟨⟨2830954258, 104485552128⟩, 16,
    [⟨⟨1047318994, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨196372306, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨662756500, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨629100946, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r4799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2830954258 104485552128 :=
  path (face J) hinv route10r4799 (by decide +kernel)

/-- Row (2,10), `t = 5155 + 177147z`: buyer `3040931602 + 104485552128z`. -/
def route10r5155 : Chain :=
  ⟨⟨3040931602, 104485552128⟩, 16,
    [⟨⟨2565786034, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨711914482, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨632812852, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1125000667, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r5155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3040931602 104485552128 :=
  path (face J) hinv route10r5155 (by decide +kernel)

/-- Row (2,10), `t = 5240 + 177147z`: buyer `3091066642 + 104485552128z`. -/
def route10r5240 : Chain :=
  ⟨⟨3091066642, 104485552128⟩, 16,
    [⟨⟨2608087474, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2287096507, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1221162130, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨686903698, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r5240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3091066642 104485552128 :=
  path (face J) hinv route10r5240 (by decide +kernel)

/-- Row (2,10), `t = 5335 + 177147z`: buyer `3147099922 + 104485552128z`. -/
def route10r5335 : Chain :=
  ⟨⟨3147099922, 104485552128⟩, 16,
    [⟨⟨2655365554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2328555826, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨145534699, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨736769620, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r5335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3147099922 104485552128 :=
  path (face J) hinv route10r5335 (by decide +kernel)

/-- Row (2,10), `t = 5344 + 177147z`: buyer `3152408338 + 104485552128z`. -/
def route10r5344 : Chain :=
  ⟨⟨3152408338, 104485552128⟩, 16,
    [⟨⟨583120891, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨830263924, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r5344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3152408338 104485552128 :=
  path (face J) hinv route10r5344 (by decide +kernel)

/-- Row (2,10), `t = 5358 + 177147z`: buyer `3160665874 + 104485552128z`. -/
def route10r5358 : Chain :=
  ⟨⟨3160665874, 104485552128⟩, 16,
    [⟨⟨2666811826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨936493588, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨34684948, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2338593355, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r5358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3160665874 104485552128 :=
  path (face J) hinv route10r5358 (by decide +kernel)

/-- Row (2,10), `t = 5433 + 177147z`: buyer `3204902674 + 104485552128z`. -/
def route10r5433 : Chain :=
  ⟨⟨3204902674, 104485552128⟩, 16,
    [⟨⟨2704136626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨422044795, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨15631282, 509607936⟩, true, 21, 21⟩,
     ⟨⟨500201236, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨750301867, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨592831099, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r5433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3204902674 104485552128 :=
  path (face J) hinv route10r5433 (by decide +kernel)

/-- Row (2,10), `t = 5437 + 177147z`: buyer `3207261970 + 104485552128z`. -/
def route10r5437 : Chain :=
  ⟨⟨3207261970, 104485552128⟩, 16,
    [⟨⟨2706127282, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2252562580, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1501708402, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨1186535026, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r5437_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3207261970 104485552128 :=
  path (face J) hinv route10r5437 (by decide +kernel)

/-- Row (2,10), `t = 5447 + 177147z`: buyer `3213160210 + 104485552128z`. -/
def route10r5447 : Chain :=
  ⟨⟨3213160210, 104485552128⟩, 16,
    [⟨⟨2377434187, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1188717076, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨141044059, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨714035602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r5447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3213160210 104485552128 :=
  path (face J) hinv route10r5447 (by decide +kernel)

/-- Row (2,10), `t = 5609 + 177147z`: buyer `3308711698 + 104485552128z`. -/
def route10r5609 : Chain :=
  ⟨⟨3308711698, 104485552128⟩, 16,
    [⟨⟨1224066619, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨290476747, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨735269266, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r5609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3308711698 104485552128 :=
  path (face J) hinv route10r5609 (by decide +kernel)

/-- Row (2,10), `t = 5744 + 177147z`: buyer `3388337938 + 104485552128z`. -/
def route10r5744 : Chain :=
  ⟨⟨3388337938, 104485552128⟩, 16,
    [⟨⟨1608136948, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨1253524555, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2323963, 71663616⟩, false, 15, 15⟩,
     ⟨⟨626762251, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨752963986, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r5744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3388337938 104485552128 :=
  path (face J) hinv route10r5744 (by decide +kernel)

/-- Row (2,10), `t = 5879 + 177147z`: buyer `3467964178 + 104485552128z`. -/
def route10r5879 : Chain :=
  ⟨⟨3467964178, 104485552128⟩, 16,
    [⟨⟨2926094770, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1282982491, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨96332338, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨541258228, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨240559147, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨770658706, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r5879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3467964178 104485552128 :=
  path (face J) hinv route10r5879 (by decide +kernel)

/-- Row (2,10), `t = 5983 + 177147z`: buyer `3529305874 + 104485552128z`. -/
def route10r5983 : Chain :=
  ⟨⟨3529305874, 104485552128⟩, 16,
    [⟨⟨1859058235, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨40802347, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨619686100, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨1305676018, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r5983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3529305874 104485552128 :=
  path (face J) hinv route10r5983 (by decide +kernel)

/-- Row (2,10), `t = 6108 + 177147z`: buyer `3603033874 + 104485552128z`. -/
def route10r6108 : Chain :=
  ⟨⟨3603033874, 104485552128⟩, 16,
    [⟨⟨3040059826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1499570866, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2665903771, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r6108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3603033874 104485552128 :=
  path (face J) hinv route10r6108 (by decide +kernel)

/-- Row (2,10), `t = 6131 + 177147z`: buyer `3616599826 + 104485552128z`. -/
def route10r6131 : Chain :=
  ⟨⟨3616599826, 104485552128⟩, 16,
    [⟨⟨2675941300, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨211671154, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨668985364, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨31358683, 905969664⟩, true, 25, 25⟩,
     ⟨⟨803688850, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r6131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3616599826 104485552128 :=
  path (face J) hinv route10r6131 (by decide +kernel)

/-- Row (2,10), `t = 6154 + 177147z`: buyer `3630165778 + 104485552128z`. -/
def route10r6154 : Chain :=
  ⟨⟨3630165778, 104485552128⟩, 16,
    [⟨⟨3062952370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2685978802, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1434139570, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2685978811, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r6154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3630165778 104485552128 :=
  path (face J) hinv route10r6154 (by decide +kernel)

/-- Row (2,10), `t = 6336 + 177147z`: buyer `3737513746 + 104485552128z`. -/
def route10r6336 : Chain :=
  ⟨⟨3737513746, 104485552128⟩, 16,
    [⟨⟨3153527218, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1555540948, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3845179, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2074054420, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1382703067, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r6336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3737513746 104485552128 :=
  path (face J) hinv route10r6336 (by decide +kernel)

/-- Row (2,10), `t = 6401 + 177147z`: buyer `3775852306 + 104485552128z`. -/
def route10r6401 : Chain :=
  ⟨⟨3775852306, 104485552128⟩, 16,
    [⟨⟨2793773044, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨248615794, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨349221547, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨839078290, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r6401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3775852306 104485552128 :=
  path (face J) hinv route10r6401 (by decide +kernel)

/-- Row (2,10), `t = 6428 + 177147z`: buyer `3791777554 + 104485552128z`. -/
def route10r6428 : Chain :=
  ⟨⟨3791777554, 104485552128⟩, 16,
    [⟨⟨1402778107, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨842617234, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r6428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3791777554 104485552128 :=
  path (face J) hinv route10r6428 (by decide +kernel)

/-- Row (2,10), `t = 6480 + 177147z`: buyer `3822448402 + 104485552128z`. -/
def route10r6480 : Chain :=
  ⟨⟨3822448402, 104485552128⟩, 16,
    [⟨⟨3579503572, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6214411, 169869312⟩, false, 21, 21⟩,
     ⟨⟨707062420, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1060593652, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r6480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3822448402 104485552128 :=
  path (face J) hinv route10r6480 (by decide +kernel)

/-- Row (2,10), `t = 6525 + 177147z`: buyer `3848990482 + 104485552128z`. -/
def route10r6525 : Chain :=
  ⟨⟨3848990482, 104485552128⟩, 16,
    [⟨⟨2703269035, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨3203874226, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨711972082, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨711972091, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r6525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3848990482 104485552128 :=
  path (face J) hinv route10r6525 (by decide +kernel)

/-- Row (2,10), `t = 6698 + 177147z`: buyer `3951030034 + 104485552128z`. -/
def route10r6698 : Chain :=
  ⟨⟨3951030034, 104485552128⟩, 16,
    [⟨⟨3333681586, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1461693979, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1560900754, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨878006674, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r6698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3951030034 104485552128 :=
  path (face J) hinv route10r6698 (by decide +kernel)

/-- Row (2,10), `t = 6701 + 177147z`: buyer `3952799506 + 104485552128z`. -/
def route10r6701 : Chain :=
  ⟨⟨3952799506, 104485552128⟩, 16,
    [⟨⟨1462348603, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨97599988, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨3701569906, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r6701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3952799506 104485552128 :=
  path (face J) hinv route10r6701 (by decide +kernel)

/-- Row (2,10), `t = 6743 + 177147z`: buyer `3977572114 + 104485552128z`. -/
def route10r6743 : Chain :=
  ⟨⟨3977572114, 104485552128⟩, 16,
    [⟨⟨1887793012, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨2943026587, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨110488114, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨1655452459, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨883904914, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r6743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3977572114 104485552128 :=
  path (face J) hinv route10r6743 (by decide +kernel)

/-- Row (2,10), `t = 6858 + 177147z`: buyer `4045401874 + 104485552128z`. -/
def route10r6858 : Chain :=
  ⟨⟨4045401874, 104485552128⟩, 16,
    [⟨⟨3413307826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨947071675, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨280613746, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2993214187, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r6858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4045401874 104485552128 :=
  path (face J) hinv route10r6858 (by decide +kernel)

/-- Row (2,10), `t = 6897 + 177147z`: buyer `4068405010 + 104485552128z`. -/
def route10r6897 : Chain :=
  ⟨⟨4068405010, 104485552128⟩, 16,
    [⟨⟨3432716722, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3386513611, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨376279282, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨357171346, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1428685435, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r6897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4068405010 104485552128 :=
  path (face J) hinv route10r6897 (by decide +kernel)

/-- Row (2,10), `t = 6973 + 177147z`: buyer `4113231634 + 104485552128z`. -/
def route10r6973 : Chain :=
  ⟨⟨4113231634, 104485552128⟩, 16,
    [⟨⟨3470539186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨867634795, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨3043401778, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3043401787, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r6973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4113231634 104485552128 :=
  path (face J) hinv route10r6973 (by decide +kernel)

/-- Row (2,10), `t = 7220 + 177147z`: buyer `4258918162 + 104485552128z`. -/
def route10r7220 : Chain :=
  ⟨⟨4258918162, 104485552128⟩, 16,
    [⟨⟨3151196020, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨196949755, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2658821554, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨946426258, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r7220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4258918162 104485552128 :=
  path (face J) hinv route10r7220 (by decide +kernel)

/-- Row (2,10), `t = 7246 + 177147z`: buyer `4274253586 + 104485552128z`. -/
def route10r7246 : Chain :=
  ⟨⟨4274253586, 104485552128⟩, 16,
    [⟨⟨2251458676, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨250162075, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨3162542779, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r7246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4274253586 104485552128 :=
  path (face J) hinv route10r7246 (by decide +kernel)

/-- Row (2,10), `t = 7373 + 177147z`: buyer `4349161234 + 104485552128z`. -/
def route10r7373 : Chain :=
  ⟨⟨4349161234, 104485552128⟩, 16,
    [⟨⟨3669604786, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1608983668, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2413475506, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨966480274, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r7373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4349161234 104485552128 :=
  path (face J) hinv route10r7373 (by decide +kernel)

/-- Row (2,10), `t = 7674 + 177147z`: buyer `4526698258 + 104485552128z`. -/
def route10r7674 : Chain :=
  ⟨⟨4526698258, 104485552128⟩, 16,
    [⟨⟨894162619, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1674663796, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨37256779, 859963392⟩, false, 17, 17⟩,
     ⟨⟨3349327924, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r7674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4526698258 104485552128 :=
  path (face J) hinv route10r7674 (by decide +kernel)

/-- Row (2,10), `t = 7704 + 177147z`: buyer `4544392978 + 104485552128z`. -/
def route10r7704 : Chain :=
  ⟨⟨4544392978, 104485552128⟩, 16,
    [⟨⟨1681210171, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨448828939, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨448828948, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1260907723, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨210151243, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1063890811, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r7704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4544392978 104485552128 :=
  path (face J) hinv route10r7704 (by decide +kernel)

/-- Row (2,10), `t = 7947 + 177147z`: buyer `4687720210 + 104485552128z`. -/
def route10r7947 : Chain :=
  ⟨⟨4687720210, 104485552128⟩, 16,
    [⟨⟨3955263922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3468468907, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨216779410, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3468468916, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r7947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4687720210 104485552128 :=
  path (face J) hinv route10r7947 (by decide +kernel)

/-- Row (2,10), `t = 8014 + 177147z`: buyer `4727238418 + 104485552128z`. -/
def route10r8014 : Chain :=
  ⟨⟨4727238418, 104485552128⟩, 16,
    [⟨⟨2243591668, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨2951191666, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1967460571, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7295122, 161243136⟩, true, 13, 13⟩,
     ⟨⟨1748854324, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r8014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4727238418 104485552128 :=
  path (face J) hinv route10r8014 (by decide +kernel)

/-- Row (2,10), `t = 8017 + 177147z`: buyer `4729007890 + 104485552128z`. -/
def route10r8017 : Chain :=
  ⟨⟨4729007890, 104485552128⟩, 16,
    [⟨⟨3990100402, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1749508939, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1245500020, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r8017_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4729007890 104485552128 :=
  path (face J) hinv route10r8017 (by decide +kernel)

/-- Row (2,10), `t = 8048 + 177147z`: buyer `4747292434 + 104485552128z`. -/
def route10r8048 : Chain :=
  ⟨⟨4747292434, 104485552128⟩, 16,
    [⟨⟨439068340, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17365492, 382205952⟩, false, 19, 19⟩,
     ⟨⟨1054953874, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r8048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4747292434 104485552128 :=
  path (face J) hinv route10r8048 (by decide +kernel)

/-- Row (2,10), `t = 8292 + 177147z`: buyer `4891209490 + 104485552128z`. -/
def route10r8292 : Chain :=
  ⟨⟨4891209490, 104485552128⟩, 16,
    [⟨⟨4126958002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2035705330, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3619031707, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r8292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4891209490 104485552128 :=
  path (face J) hinv route10r8292 (by decide +kernel)

/-- Row (2,10), `t = 8309 + 177147z`: buyer `4901236498 + 104485552128z`. -/
def route10r8309 : Chain :=
  ⟨⟨4901236498, 104485552128⟩, 16,
    [⟨⟨3626450740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨509969611, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1089163666, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r8309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4901236498 104485552128 :=
  path (face J) hinv route10r8309 (by decide +kernel)

/-- Row (2,10), `t = 8415 + 177147z`: buyer `4963757842 + 104485552128z`. -/
def route10r8415 : Chain :=
  ⟨⟨4963757842, 104485552128⟩, 16,
    [⟨⟨4188170674, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨918177652, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2754534322, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4131799444, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r8415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4963757842 104485552128 :=
  path (face J) hinv route10r8415 (by decide +kernel)

/-- Row (2,10), `t = 8444 + 177147z`: buyer `4980862738 + 104485552128z`. -/
def route10r8444 : Chain :=
  ⟨⟨4980862738, 104485552128⟩, 16,
    [⟨⟨4202602930, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3685366612, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1842683284, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1749109492, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1106858386, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r8444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4980862738 104485552128 :=
  path (face J) hinv route10r8444 (by decide +kernel)

/-- Row (2,10), `t = 8548 + 177147z`: buyer `5042204434 + 104485552128z`. -/
def route10r8548 : Chain :=
  ⟨⟨5042204434, 104485552128⟩, 16,
    [⟨⟨4254359986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨885325330, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨233172082, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2798065243, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3983963995, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r8548_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5042204434 104485552128 :=
  path (face J) hinv route10r8548 (by decide +kernel)

/-- Row (2,10), `t = 8615 + 177147z`: buyer `5081722642 + 104485552128z`. -/
def route10r8615 : Chain :=
  ⟨⟨5081722642, 104485552128⟩, 16,
    [⟨⟨4287703474, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1879996690, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨752847796, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨2676792178, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨1129271698, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r8615_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5081722642 104485552128 :=
  path (face J) hinv route10r8615 (by decide +kernel)

/-- Row (2,10), `t = 8704 + 177147z`: buyer `5134216978 + 104485552128z`. -/
def route10r8704 : Chain :=
  ⟨⟨5134216978, 104485552128⟩, 16,
    [⟨⟨2704443508, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3605924683, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨1899417115, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r8704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5134216978 104485552128 :=
  path (face J) hinv route10r8704 (by decide +kernel)

/-- Row (2,10), `t = 8766 + 177147z`: buyer `5170786066 + 104485552128z`. -/
def route10r8766 : Chain :=
  ⟨⟨5170786066, 104485552128⟩, 16,
    [⟨⟨4362850738, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3825891883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3825891892, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r8766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5170786066 104485552128 :=
  path (face J) hinv route10r8766 (by decide +kernel)

/-- Row (2,10), `t = 8783 + 177147z`: buyer `5180813074 + 104485552128z`. -/
def route10r8783 : Chain :=
  ⟨⟨5180813074, 104485552128⟩, 16,
    [⟨⟨4312474795, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨539059348, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨958327732, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r8783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5180813074 104485552128 :=
  path (face J) hinv route10r8783 (by decide +kernel)

/-- Row (2,10), `t = 8795 + 177147z`: buyer `5187890962 + 104485552128z`. -/
def route10r8795 : Chain :=
  ⟨⟨5187890962, 104485552128⟩, 16,
    [⟨⟨3838547890, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10674676, 214990848⟩, false, 15, 15⟩,
     ⟨⟨269897842, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1152864658, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r8795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5187890962 104485552128 :=
  path (face J) hinv route10r8795 (by decide +kernel)

/-- Row (2,10), `t = 8838 + 177147z`: buyer `5213253394 + 104485552128z`. -/
def route10r8838 : Chain :=
  ⟨⟨5213253394, 104485552128⟩, 16,
    [⟨⟨1373037931, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1446492466, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3857313691, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r8838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5213253394 104485552128 :=
  path (face J) hinv route10r8838 (by decide +kernel)

/-- Row (2,10), `t = 9039 + 177147z`: buyer `5331808018 + 104485552128z`. -/
def route10r9039 : Chain :=
  ⟨⟨5331808018, 104485552128⟩, 16,
    [⟨⟨4498713010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1872349588, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2958774706, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3945032884, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r9039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5331808018 104485552128 :=
  path (face J) hinv route10r9039 (by decide +kernel)

/-- Row (2,10), `t = 9263 + 177147z`: buyer `5463928594 + 104485552128z`. -/
def route10r9263 : Chain :=
  ⟨⟨5463928594, 104485552128⟩, 16,
    [⟨⟨4610189746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4042789588, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨92530, 1769472⟩, false, 16, 16⟩,
     ⟨⟨852775858, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1214206354, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r9263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5463928594 104485552128 :=
  path (face J) hinv route10r9263 (by decide +kernel)

/-- Row (2,10), `t = 9312 + 177147z`: buyer `5492829970 + 104485552128z`. -/
def route10r9312 : Chain :=
  ⟨⟨5492829970, 104485552128⟩, 16,
    [⟨⟨3255010354, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨857286676, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4064173876, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r9312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5492829970 104485552128 :=
  path (face J) hinv route10r9312 (by decide +kernel)

/-- Row (2,10), `t = 9749 + 177147z`: buyer `5750583058 + 104485552128z`. -/
def route10r9749 : Chain :=
  ⟨⟨5750583058, 104485552128⟩, 16,
    [⟨⟨4254886747, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1277907346, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r9749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5750583058 104485552128 :=
  path (face J) hinv route10r9749 (by decide +kernel)

/-- Row (2,10), `t = 9830 + 177147z`: buyer `5798358802 + 104485552128z`. -/
def route10r9830 : Chain :=
  ⟨⟨5798358802, 104485552128⟩, 16,
    [⟨⟨4892365234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1031983291, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨2145118132, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2413257940, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨603314443, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1288524178, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r9830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5798358802 104485552128 :=
  path (face J) hinv route10r9830 (by decide +kernel)

/-- Row (2,10), `t = 9928 + 177147z`: buyer `5856161554 + 104485552128z`. -/
def route10r9928 : Chain :=
  ⟨⟨5856161554, 104485552128⟩, 16,
    [⟨⟨4941136306, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2166502411, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1083251188, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1370989810, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r9928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5856161554 104485552128 :=
  path (face J) hinv route10r9928 (by decide +kernel)

/-- Row (2,10), `t = 9930 + 177147z`: buyer `5857341202 + 104485552128z`. -/
def route10r9930 : Chain :=
  ⟨⟨5857341202, 104485552128⟩, 16,
    [⟨⟨4333877659, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r9930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5857341202 104485552128 :=
  path (face J) hinv route10r9930 (by decide +kernel)

/-- Row (2,10), `t = 9947 + 177147z`: buyer `5867368210 + 104485552128z`. -/
def route10r9947 : Chain :=
  ⟨⟨5867368210, 104485552128⟩, 16,
    [⟨⟨4341296692, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1627986196, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1738479403, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨1303859602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r9947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5867368210 104485552128 :=
  path (face J) hinv route10r9947 (by decide +kernel)

/-- Row (2,10), `t = 9983 + 177147z`: buyer `5888601874 + 104485552128z`. -/
def route10r9983 : Chain :=
  ⟨⟨5888601874, 104485552128⟩, 16,
    [⟨⟨4968507826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2178503794, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨516969163, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1308578194, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r9983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5888601874 104485552128 :=
  path (face J) hinv route10r9983 (by decide +kernel)

/-- Row (2,10), `t = 10217 + 177147z`: buyer `6026620690 + 104485552128z`. -/
def route10r10217 : Chain :=
  ⟨⟨6026620690, 104485552128⟩, 16,
    [⟨⟨5084961202, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4459128436, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2821792276, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨278695531, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3013310386, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨1339249042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r10217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6026620690 104485552128 :=
  path (face J) hinv route10r10217 (by decide +kernel)

/-- Row (2,10), `t = 10433 + 177147z`: buyer `6154022674 + 104485552128z`. -/
def route10r10433 : Chain :=
  ⟨⟨6154022674, 104485552128⟩, 16,
    [⟨⟨4553393842, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨240120379, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1138348459, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1367560594, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r10433_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6154022674 104485552128 :=
  path (face J) hinv route10r10433 (by decide +kernel)

/-- Row (2,10), `t = 10496 + 177147z`: buyer `6191181586 + 104485552128z`. -/
def route10r10496 : Chain :=
  ⟨⟨6191181586, 104485552128⟩, 16,
    [⟨⟨4580887924, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2898843058, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨3435665842, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1375818130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r10496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6191181586 104485552128 :=
  path (face J) hinv route10r10496 (by decide +kernel)

/-- Row (2,10), `t = 10546 + 177147z`: buyer `6220672786 + 104485552128z`. -/
def route10r10546 : Chain :=
  ⟨⟨6220672786, 104485552128⟩, 16,
    [⟨⟨2952389620, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨2457549739, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3452031451, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1150677163, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5825303092, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r10546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6220672786 104485552128 :=
  path (face J) hinv route10r10546 (by decide +kernel)

/-- Row (2,10), `t = 10749 + 177147z`: buyer `6340407058 + 104485552128z`. -/
def route10r10749 : Chain :=
  ⟨⟨6340407058, 104485552128⟩, 16,
    [⟨⟨4691300635, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r10749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6340407058 104485552128 :=
  path (face J) hinv route10r10749 (by decide +kernel)

/-- Row (2,10), `t = 11145 + 177147z`: buyer `6573977362 + 104485552128z`. -/
def route10r11145 : Chain :=
  ⟨⟨6573977362, 104485552128⟩, 16,
    [⟨⟨5546793394, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1216030132, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨228005650, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨5194253746, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨5472135604, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r11145_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6573977362 104485552128 :=
  path (face J) hinv route10r11145 (by decide +kernel)

/-- Row (2,10), `t = 11265 + 177147z`: buyer `6644756242 + 104485552128z`. -/
def route10r11265 : Chain :=
  ⟨⟨6644756242, 104485552128⟩, 16,
    [⟨⟨5606513074, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨875029627, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨6222432916, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨614561275, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r11265_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6644756242 104485552128 :=
  path (face J) hinv route10r11265 (by decide +kernel)

/-- Row (2,10), `t = 11468 + 177147z`: buyer `6764490514 + 104485552128z`. -/
def route10r11468 : Chain :=
  ⟨⟨6764490514, 104485552128⟩, 16,
    [⟨⟨3210490612, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨2502541108, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨131969899, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨938452555, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨14663323, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1503220114, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r11468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6764490514 104485552128 :=
  path (face J) hinv route10r11468 (by decide +kernel)

/-- Row (2,10), `t = 11621 + 177147z`: buyer `6854733586 + 104485552128z`. -/
def route10r11621 : Chain :=
  ⟨⟨6854733586, 104485552128⟩, 16,
    [⟨⟨5783681458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2535926770, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨601787323, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨6093096724, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨237743092, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1523274130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r11621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6854733586 104485552128 :=
  path (face J) hinv route10r11621 (by decide +kernel)

/-- Row (2,10), `t = 11741 + 177147z`: buyer `6925512466 + 104485552128z`. -/
def route10r11741 : Chain :=
  ⟨⟨6925512466, 104485552128⟩, 16,
    [⟨⟨3286913140, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨2052003691, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨2562111604, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2562111316, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4864008754, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r11741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6925512466 104485552128 :=
  path (face J) hinv route10r11741 (by decide +kernel)

/-- Row (2,10), `t = 11855 + 177147z`: buyer `6992752402 + 104485552128z`. -/
def route10r11855 : Chain :=
  ⟨⟨6992752402, 104485552128⟩, 16,
    [⟨⟨5900134834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1475033707, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨5173974388, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨613904212, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1553944978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r11855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6992752402 104485552128 :=
  path (face J) hinv route10r11855 (by decide +kernel)

/-- Row (2,10), `t = 12296 + 177147z`: buyer `7252864786 + 104485552128z`. -/
def route10r12296 : Chain :=
  ⟨⟨7252864786, 104485552128⟩, 16,
    [⟨⟨2683216459, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1341608338, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨53061652, 764411904⟩, false, 20, 20⟩,
     ⟨⟨1611747730, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r12296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7252864786 104485552128 :=
  path (face J) hinv route10r12296 (by decide +kernel)

/-- Row (2,10), `t = 12657 + 177147z`: buyer `7465791250 + 104485552128z`. -/
def route10r12657 : Chain :=
  ⟨⟨7465791250, 104485552128⟩, 16,
    [⟨⟨3543334516, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨5523978331, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1747821268, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨517873042, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨46085131, 644972544⟩, false, 15, 15⟩,
     ⟨⟨4660856722, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r12657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7465791250 104485552128 :=
  path (face J) hinv route10r12657 (by decide +kernel)

/-- Row (2,10), `t = 12683 + 177147z`: buyer `7481126674 + 104485552128z`. -/
def route10r12683 : Chain :=
  ⟨⟨7481126674, 104485552128⟩, 16,
    [⟨⟨5535325099, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨259468363, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨194601268, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1662472594, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r12683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7481126674 104485552128 :=
  path (face J) hinv route10r12683 (by decide +kernel)

/-- Row (2,10), `t = 13295 + 177147z`: buyer `7842098962 + 104485552128z`. -/
def route10r13295 : Chain :=
  ⟨⟨7842098962, 104485552128⟩, 16,
    [⟨⟨5802410395, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1742688658, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r13295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7842098962 104485552128 :=
  path (face J) hinv route10r13295 (by decide +kernel)

/-- Row (2,10), `t = 13358 + 177147z`: buyer `7879257874 + 104485552128z`. -/
def route10r13358 : Chain :=
  ⟨⟨7879257874, 104485552128⟩, 16,
    [⟨⟨6648123826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1402338619, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨5829904468, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨57644308, 764411904⟩, false, 20, 20⟩,
     ⟨⟨48637387, 644972544⟩, true, 15, 15⟩,
     ⟨⟨1750946194, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r13358_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7879257874 104485552128 :=
  path (face J) hinv route10r13358 (by decide +kernel)

/-- Row (2,10), `t = 13457 + 177147z`: buyer `7937650450 + 104485552128z`. -/
def route10r13457 : Chain :=
  ⟨⟨7937650450, 104485552128⟩, 16,
    [⟨⟨4404832084, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨45883666, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1763922322, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r13457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7937650450 104485552128 :=
  path (face J) hinv route10r13457 (by decide +kernel)

/-- Row (2,10), `t = 13535 + 177147z`: buyer `7983656722 + 104485552128z`. -/
def route10r13535 : Chain :=
  ⟨⟨7983656722, 104485552128⟩, 16,
    [⟨⟨7096583755, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3322771723, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2803588651, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨2953574866, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r13535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7983656722 104485552128 :=
  path (face J) hinv route10r13535 (by decide +kernel)

/-- Row (2,10), `t = 13597 + 177147z`: buyer `8020225810 + 104485552128z`. -/
def route10r13597 : Chain :=
  ⟨⟨8020225810, 104485552128⟩, 16,
    [⟨⟨3337991659, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨23180491, 301989888⟩, true, 25, 25⟩,
     ⟨⟨9779275, 127401984⟩, false, 19, 19⟩,
     ⟨⟨741775924, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r13597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8020225810 104485552128 :=
  path (face J) hinv route10r13597 (by decide +kernel)

/-- Row (2,10), `t = 13614 + 177147z`: buyer `8030252818 + 104485552128z`. -/
def route10r13614 : Chain :=
  ⟨⟨8030252818, 104485552128⟩, 16,
    [⟨⟨6775525810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5941626418, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1409975803, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r13614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8030252818 104485552128 :=
  path (face J) hinv route10r13614 (by decide +kernel)

/-- Row (2,10), `t = 13655 + 177147z`: buyer `8054435602 + 104485552128z`. -/
def route10r13655 : Chain :=
  ⟨⟨8054435602, 104485552128⟩, 16,
    [⟨⟨2979759700, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19641970, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1789874578, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r13655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8054435602 104485552128 :=
  path (face J) hinv route10r13655 (by decide +kernel)

/-- Row (2,10), `t = 13815 + 177147z`: buyer `8148807442 + 104485552128z`. -/
def route10r13815 : Chain :=
  ⟨⟨8148807442, 104485552128⟩, 16,
    [⟨⟨5723167915, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨188417044, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6029345620, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r13815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8148807442 104485552128 :=
  path (face J) hinv route10r13815 (by decide +kernel)

/-- Row (2,10), `t = 13887 + 177147z`: buyer `8191274770 + 104485552128z`. -/
def route10r13887 : Chain :=
  ⟨⟨8191274770, 104485552128⟩, 16,
    [⟨⟨6911388082, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨639221563, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨119854027, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨6060767419, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r13887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8191274770 104485552128 :=
  path (face J) hinv route10r13887 (by decide +kernel)

/-- Row (2,10), `t = 13956 + 177147z`: buyer `8231972626 + 104485552128z`. -/
def route10r13956 : Chain :=
  ⟨⟨8231972626, 104485552128⟩, 16,
    [⟨⟨6090879979, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r13956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8231972626 104485552128 :=
  path (face J) hinv route10r13956 (by decide +kernel)

/-- Row (2,10), `t = 13986 + 177147z`: buyer `8249667346 + 104485552128z`. -/
def route10r13986 : Chain :=
  ⟨⟨8249667346, 104485552128⟩, 16,
    [⟨⟨6960656818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3051986194, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r13986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8249667346 104485552128 :=
  path (face J) hinv route10r13986 (by decide +kernel)

/-- Row (2,10), `t = 14204 + 177147z`: buyer `8378248978 + 104485552128z`. -/
def route10r14204 : Chain :=
  ⟨⟨8378248978, 104485552128⟩, 16,
    [⟨⟨7069147570, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3099555307, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨232729138, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨4413234034, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨1861833106, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r14204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8378248978 104485552128 :=
  path (face J) hinv route10r14204 (by decide +kernel)

/-- Row (2,10), `t = 14213 + 177147z`: buyer `8383557394 + 104485552128z`. -/
def route10r14213 : Chain :=
  ⟨⟨8383557394, 104485552128⟩, 16,
    [⟨⟨3978914932, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨7850720404, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2326139380, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1550759572, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨218075563, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1863012754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r14213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8383557394 104485552128 :=
  path (face J) hinv route10r14213 (by decide +kernel)

/-- Row (2,10), `t = 14482 + 177147z`: buyer `8542220050 + 104485552128z`. -/
def route10r14482 : Chain :=
  ⟨⟨8542220050, 104485552128⟩, 16,
    [⟨⟨6320433682, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2249802811, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r14482_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8542220050 104485552128 :=
  path (face J) hinv route10r14482 (by decide +kernel)

/-- Row (2,10), `t = 14657 + 177147z`: buyer `8645439250 + 104485552128z`. -/
def route10r14657 : Chain :=
  ⟨⟨8645439250, 104485552128⟩, 16,
    [⟨⟨7294589362, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6396806107, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨126499339, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1517992075, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨6071968306, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r14657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8645439250 104485552128 :=
  path (face J) hinv route10r14657 (by decide +kernel)

/-- Row (2,10), `t = 14825 + 177147z`: buyer `8744529682 + 104485552128z`. -/
def route10r14825 : Chain :=
  ⟨⟨8744529682, 104485552128⟩, 16,
    [⟨⟨7378196914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4852592731, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨6470123698, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3639444427, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1943228818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r14825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8744529682 104485552128 :=
  path (face J) hinv route10r14825 (by decide +kernel)

/-- Row (2,10), `t = 14910 + 177147z`: buyer `8794664722 + 104485552128z`. -/
def route10r14910 : Chain :=
  ⟨⟨8794664722, 104485552128⟩, 16,
    [⟨⟨7420498354, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1158145147, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨343154107, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨6507218836, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6507218827, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r14910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8794664722 104485552128 :=
  path (face J) hinv route10r14910 (by decide +kernel)

/-- Row (2,10), `t = 14928 + 177147z`: buyer `8805281554 + 104485552128z`. -/
def route10r14928 : Chain :=
  ⟨⟨8805281554, 104485552128⟩, 16,
    [⟨⟨5217944626, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2748546964, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3257537140, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r14928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8805281554 104485552128 :=
  path (face J) hinv route10r14928 (by decide +kernel)

/-- Row (2,10), `t = 15048 + 177147z`: buyer `8876060434 + 104485552128z`. -/
def route10r15048 : Chain :=
  ⟨⟨8876060434, 104485552128⟩, 16,
    [⟨⟨6567443947, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r15048_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8876060434 104485552128 :=
  path (face J) hinv route10r15048 (by decide +kernel)

/-- Row (2,10), `t = 15068 + 177147z`: buyer `8887856914 + 104485552128z`. -/
def route10r15068 : Chain :=
  ⟨⟨8887856914, 104485552128⟩, 16,
    [⟨⟨4218260212, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨6576172219, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨246884914, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨1481309515, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨3511252180, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21674395, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1975079314, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r15068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8887856914 104485552128 :=
  path (face J) hinv route10r15068 (by decide +kernel)

/-- Row (2,10), `t = 15118 + 177147z`: buyer `8917348114 + 104485552128z`. -/
def route10r15118 : Chain :=
  ⟨⟨8917348114, 104485552128⟩, 16,
    [⟨⟨7524012466, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨782867323, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3298996459, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r15118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8917348114 104485552128 :=
  path (face J) hinv route10r15118 (by decide +kernel)

/-- Row (2,10), `t = 15131 + 177147z`: buyer `8925015826 + 104485552128z`. -/
def route10r15131 : Chain :=
  ⟨⟨8925015826, 104485552128⟩, 16,
    [⟨⟨7530482098, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6603666292, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2089441396, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨87060043, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1983336850, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r15131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8925015826 104485552128 :=
  path (face J) hinv route10r15131 (by decide +kernel)

/-- Row (2,10), `t = 15180 + 177147z`: buyer `8953917202 + 104485552128z`. -/
def route10r15180 : Chain :=
  ⟨⟨8953917202, 104485552128⟩, 16,
    [⟨⟨8384829643, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨698735755, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨6625050580, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r15180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8953917202 104485552128 :=
  path (face J) hinv route10r15180 (by decide +kernel)

/-- Row (2,10), `t = 15203 + 177147z`: buyer `8967483154 + 104485552128z`. -/
def route10r15203 : Chain :=
  ⟨⟨8967483154, 104485552128⟩, 16,
    [⟨⟨7566313906, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6635088091, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1244079019, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1992774034, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r15203_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8967483154 104485552128 :=
  path (face J) hinv route10r15203 (by decide +kernel)

/-- Row (2,10), `t = 15226 + 177147z`: buyer `8981049106 + 104485552128z`. -/
def route10r15226 : Chain :=
  ⟨⟨8981049106, 104485552128⟩, 16,
    [⟨⟨7577760178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6645125611, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨622980523, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2491922107, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r15226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8981049106 104485552128 :=
  path (face J) hinv route10r15226 (by decide +kernel)

/-- Row (2,10), `t = 15298 + 177147z`: buyer `9023516434 + 104485552128z`. -/
def route10r15298 : Chain :=
  ⟨⟨9023516434, 104485552128⟩, 16,
    [⟨⟨6676547419, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r15298_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9023516434 104485552128 :=
  path (face J) hinv route10r15298 (by decide +kernel)

/-- Row (2,10), `t = 15345 + 177147z`: buyer `9051238162 + 104485552128z`. -/
def route10r15345 : Chain :=
  ⟨⟨9051238162, 104485552128⟩, 16,
    [⟨⟨7636982194, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1191932596, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨111743668, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨1412660683, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨3348529435, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r15345_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9051238162 104485552128 :=
  path (face J) hinv route10r15345 (by decide +kernel)

/-- Row (2,10), `t = 15710 + 177147z`: buyer `9266523922 + 104485552128z`. -/
def route10r15710 : Chain :=
  ⟨⟨9266523922, 104485552128⟩, 16,
    [⟨⟨4397979124, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨2745636715, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨610141492, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3428174971, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r15710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9266523922 104485552128 :=
  path (face J) hinv route10r15710 (by decide +kernel)

/-- Row (2,10), `t = 15887 + 177147z`: buyer `9370922770 + 104485552128z`. -/
def route10r15887 : Chain :=
  ⟨⟨9370922770, 104485552128⟩, 16,
    [⟨⟨4447527796, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨6933595195, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3466797652, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨822687346, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨2082427282, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r15887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9370922770 104485552128 :=
  path (face J) hinv route10r15887 (by decide +kernel)

/-- Row (2,10), `t = 16002 + 177147z`: buyer `9438752530 + 104485552128z`. -/
def route10r16002 : Chain :=
  ⟨⟨9438752530, 104485552128⟩, 16,
    [⟨⟨6629137579, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨17263378, 191102976⟩, true, 18, 18⟩,
     ⟨⟨87395860, 967458816⟩, false, 14, 14⟩,
     ⟨⟨2209712635, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨6983782795, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r16002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9438752530 104485552128 :=
  path (face J) hinv route10r16002 (by decide +kernel)

/-- Row (2,10), `t = 16045 + 177147z`: buyer `9464114962 + 104485552128z`. -/
def route10r16045 : Chain :=
  ⟨⟨9464114962, 104485552128⟩, 16,
    [⟨⟨7985346994, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7002548587, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1107825067, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨2103136651, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨110907595, 1224440064⟩, false, 8, 8⟩,
     ⟨⟨7002548443, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4431300283, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r16045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9464114962 104485552128 :=
  path (face J) hinv route10r16045 (by decide +kernel)

/-- Row (2,10), `t = 16115 + 177147z`: buyer `9505402642 + 104485552128z`. -/
def route10r16115 : Chain :=
  ⟨⟨9505402642, 104485552128⟩, 16,
    [⟨⟨8020183474, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3516548779, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6675948082, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r16115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9505402642 104485552128 :=
  path (face J) hinv route10r16115 (by decide +kernel)

/-- Row (2,10), `t = 16175 + 177147z`: buyer `9540792082 + 104485552128z`. -/
def route10r16175 : Chain :=
  ⟨⟨9540792082, 104485552128⟩, 16,
    [⟨⟨8050043314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1489067380, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3529641259, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨55150642, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2120176018, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r16175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9540792082 104485552128 :=
  path (face J) hinv route10r16175 (by decide +kernel)

/-- Row (2,10), `t = 16229 + 177147z`: buyer `9572642578 + 104485552128z`. -/
def route10r16229 : Chain :=
  ⟨⟨9572642578, 104485552128⟩, 16,
    [⟨⟨7082848747, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6381761716, 69657034752⟩, true, 17, 17⟩,
     ⟨⟨2127253906, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r16229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9572642578 104485552128 :=
  path (face J) hinv route10r16229 (by decide +kernel)

/-- Row (2,10), `t = 16293 + 177147z`: buyer `9610391314 + 104485552128z`. -/
def route10r16293 : Chain :=
  ⟨⟨9610391314, 104485552128⟩, 16,
    [⟨⟨8108767666, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2847523348, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨562473748, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3555389620, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r16293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9610391314 104485552128 :=
  path (face J) hinv route10r16293 (by decide +kernel)

/-- Row (2,10), `t = 16318 + 177147z`: buyer `9625136914 + 104485552128z`. -/
def route10r16318 : Chain :=
  ⟨⟨9625136914, 104485552128⟩, 16,
    [⟨⟨8121209266, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7121689579, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8011900747, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨2253347083, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2670633595, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r16318_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9625136914 104485552128 :=
  path (face J) hinv route10r16318 (by decide +kernel)

/-- Row (2,10), `t = 16382 + 177147z`: buyer `9662885650 + 104485552128z`. -/
def route10r16382 : Chain :=
  ⟨⟨9662885650, 104485552128⟩, 16,
    [⟨⟨3574810036, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨670276882, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2147307922, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r16382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9662885650 104485552128 :=
  path (face J) hinv route10r16382 (by decide +kernel)

/-- Row (2,10), `t = 16756 + 177147z`: buyer `9883479826 + 104485552128z`. -/
def route10r16756 : Chain :=
  ⟨⟨9883479826, 104485552128⟩, 16,
    [⟨⟨3085103899, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3656419435, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r16756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9883479826 104485552128 :=
  path (face J) hinv route10r16756 (by decide +kernel)

/-- Row (2,10), `t = 16839 + 177147z`: buyer `9932435218 + 104485552128z`. -/
def route10r16839 : Chain :=
  ⟨⟨9932435218, 104485552128⟩, 16,
    [⟨⟨7847850043, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1743966676, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3923925076, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3487933387, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3674530612, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r16839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9932435218 104485552128 :=
  path (face J) hinv route10r16839 (by decide +kernel)

/-- Row (2,10), `t = 16893 + 177147z`: buyer `9964285714 + 104485552128z`. -/
def route10r16893 : Chain :=
  ⟨⟨9964285714, 104485552128⟩, 16,
    [⟨⟨8407366066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1843156891, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1166372722, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6220654516, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r16893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9964285714 104485552128 :=
  path (face J) hinv route10r16893 (by decide +kernel)

/-- Row (2,10), `t = 16999 + 177147z`: buyer `10026807058 + 104485552128z`. -/
def route10r16999 : Chain :=
  ⟨⟨10026807058, 104485552128⟩, 16,
    [⟨⟨8460118450, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7418887435, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨695520532, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1391041396, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r16999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10026807058 104485552128 :=
  path (face J) hinv route10r16999 (by decide +kernel)

/-- Row (2,10), `t = 17186 + 177147z`: buyer `10137104146 + 104485552128z`. -/
def route10r17186 : Chain :=
  ⟨⟨10137104146, 104485552128⟩, 16,
    [⟨⟨7500496843, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6328544212, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r17186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10137104146 104485552128 :=
  path (face J) hinv route10r17186 (by decide +kernel)

/-- Row (2,10), `t = 17385 + 177147z`: buyer `10254479122 + 104485552128z`. -/
def route10r17385 : Chain :=
  ⟨⟨10254479122, 104485552128⟩, 16,
    [⟨⟨6076728370, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨711313426, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3793671604, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r17385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10254479122 104485552128 :=
  path (face J) hinv route10r17385 (by decide +kernel)

/-- Row (2,10), `t = 17459 + 177147z`: buyer `10298126098 + 104485552128z`. -/
def route10r17459 : Chain :=
  ⟨⟨10298126098, 104485552128⟩, 16,
    [⟨⟨8689043890, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6102593236, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨3809818900, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3214534708, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨1071511570, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7619637835, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r17459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10298126098 104485552128 :=
  path (face J) hinv route10r17459 (by decide +kernel)

/-- Row (2,10), `t = 17637 + 177147z`: buyer `10403114770 + 104485552128z`. -/
def route10r17637 : Chain :=
  ⟨⟨10403114770, 104485552128⟩, 16,
    [⟨⟨8777628082, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7697319499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7697319508, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r17637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10403114770 104485552128 :=
  path (face J) hinv route10r17637 (by decide +kernel)

/-- Row (2,10), `t = 17828 + 177147z`: buyer `10515771154 + 104485552128z`. -/
def route10r17828 : Chain :=
  ⟨⟨10515771154, 104485552128⟩, 16,
    [⟨⟨9347352139, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3890337202, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2188314676, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨8753258827, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5539171636, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r17828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10515771154 104485552128 :=
  path (face J) hinv route10r17828 (by decide +kernel)

/-- Row (2,10), `t = 17980 + 177147z`: buyer `10605424402 + 104485552128z`. -/
def route10r17980 : Chain :=
  ⟨⟨10605424402, 104485552128⟩, 16,
    [⟨⟨8948326834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3923504731, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨49099186, 483729408⟩, false, 13, 13⟩,
     ⟨⟨4189797298, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2793198196, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r17980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10605424402 104485552128 :=
  path (face J) hinv route10r17980 (by decide +kernel)

/-- Row (2,10), `t = 18067 + 177147z`: buyer `10656739090 + 104485552128z`. -/
def route10r18067 : Chain :=
  ⟨⟨10656739090, 104485552128⟩, 16,
    [⟨⟨8991623602, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2806713172, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨554412466, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨246405547, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨8870599666, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r18067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10656739090 104485552128 :=
  path (face J) hinv route10r18067 (by decide +kernel)

/-- Row (2,10), `t = 18081 + 177147z`: buyer `10664996626 + 104485552128z`. -/
def route10r18081 : Chain :=
  ⟨⟨10664996626, 104485552128⟩, 16,
    [⟨⟨4993578667, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3945543634, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r18081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10664996626 104485552128 :=
  path (face J) hinv route10r18081 (by decide +kernel)

/-- Row (2,10), `t = 18084 + 177147z`: buyer `10666766098 + 104485552128z`. -/
def route10r18084 : Chain :=
  ⟨⟨10666766098, 104485552128⟩, 16,
    [⟨⟨9000083890, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨986549563, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨832401307, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3946198258, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r18084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10666766098 104485552128 :=
  path (face J) hinv route10r18084 (by decide +kernel)

/-- Row (2,10), `t = 18154 + 177147z`: buyer `10708053778 + 104485552128z`. -/
def route10r18154 : Chain :=
  ⟨⟨10708053778, 104485552128⟩, 16,
    [⟨⟨9034920370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3760304203, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3961472779, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1980736372, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r18154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10708053778 104485552128 :=
  path (face J) hinv route10r18154 (by decide +kernel)

/-- Row (2,10), `t = 18164 + 177147z`: buyer `10713952018 + 104485552128z`. -/
def route10r18164 : Chain :=
  ⟨⟨10713952018, 104485552128⟩, 16,
    [⟨⟨3963654811, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1881187732, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨5945482162, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨313531282, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2380878226, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r18164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10713952018 104485552128 :=
  path (face J) hinv route10r18164 (by decide +kernel)

/-- Row (2,10), `t = 18272 + 177147z`: buyer `10777653010 + 104485552128z`. -/
def route10r18272 : Chain :=
  ⟨⟨10777653010, 104485552128⟩, 16,
    [⟨⟨7974442324, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4380436, 42467328⟩, false, 19, 19⟩,
     ⟨⟨498402226, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨35043931, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2395034002, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r18272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10777653010 104485552128 :=
  path (face J) hinv route10r18272 (by decide +kernel)

/-- Row (2,10), `t = 18286 + 177147z`: buyer `10785910546 + 104485552128z`. -/
def route10r18286 : Chain :=
  ⟨⟨10785910546, 104485552128⟩, 16,
    [⟨⟨9100612018, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4489060564, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7980551956, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5985414091, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨5050193140, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r18286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10785910546 104485552128 :=
  path (face J) hinv route10r18286 (by decide +kernel)

/-- Row (2,10), `t = 18385 + 177147z`: buyer `10844303122 + 104485552128z`. -/
def route10r18385 : Chain :=
  ⟨⟨10844303122, 104485552128⟩, 16,
    [⟨⟨5146807924, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨2256681682, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨4284169138, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨5422151602, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨401640859, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨4011878548, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r18385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10844303122 104485552128 :=
  path (face J) hinv route10r18385 (by decide +kernel)

/-- Row (2,10), `t = 18801 + 177147z`: buyer `11089669906 + 104485552128z`. -/
def route10r18801 : Chain :=
  ⟨⟨11089669906, 104485552128⟩, 16,
    [⟨⟨2920736107, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8205305275, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r18801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11089669906 104485552128 :=
  path (face J) hinv route10r18801 (by decide +kernel)

/-- Row (2,10), `t = 18893 + 177147z`: buyer `11143933714 + 104485552128z`. -/
def route10r18893 : Chain :=
  ⟨⟨11143933714, 104485552128⟩, 16,
    [⟨⟨9402694066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8245455346, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3092045716, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2476429714, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r18893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11143933714 104485552128 :=
  path (face J) hinv route10r18893 (by decide +kernel)

/-- Row (2,10), `t = 18940 + 177147z`: buyer `11171655442 + 104485552128z`. -/
def route10r18940 : Chain :=
  ⟨⟨11171655442, 104485552128⟩, 16,
    [⟨⟨5884658011, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1307701810, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3099737611, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1549868779, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨4132983403, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r18940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11171655442 104485552128 :=
  path (face J) hinv route10r18940 (by decide +kernel)

/-- Row (2,10), `t = 19074 + 177147z`: buyer `11250691858 + 104485552128z`. -/
def route10r19074 : Chain :=
  ⟨⟨11250691858, 104485552128⟩, 16,
    [⟨⟨9492771250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3333538324, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨8324446267, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r19074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11250691858 104485552128 :=
  path (face J) hinv route10r19074 (by decide +kernel)

/-- Row (2,10), `t = 19226 + 177147z`: buyer `11340345106 + 104485552128z`. -/
def route10r19226 : Chain :=
  ⟨⟨11340345106, 104485552128⟩, 16,
    [⟨⟨9568416178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2018337787, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨8390781172, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨884965204, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1179953524, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨11074555, 102036672⟩, true, 6, 6⟩,
     ⟨⟨2520076690, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r19226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11340345106 104485552128 :=
  path (face J) hinv route10r19226 (by decide +kernel)

/-- Row (2,10), `t = 19296 + 177147z`: buyer `11381632786 + 104485552128z`. -/
def route10r19296 : Chain :=
  ⟨⟨11381632786, 104485552128⟩, 16,
    [⟨⟨4210665076, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6315997618, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1578999403, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r19296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11381632786 104485552128 :=
  path (face J) hinv route10r19296 (by decide +kernel)

/-- Row (2,10), `t = 19324 + 177147z`: buyer `11398147858 + 104485552128z`. -/
def route10r19324 : Chain :=
  ⟨⟨11398147858, 104485552128⟩, 16,
    [⟨⟨9617187250, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2001320884, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4216774699, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8433549739, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r19324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11398147858 104485552128 :=
  path (face J) hinv route10r19324 (by decide +kernel)

/-- Row (2,10), `t = 19483 + 177147z`: buyer `11491929874 + 104485552128z`. -/
def route10r19483 : Chain :=
  ⟨⟨11491929874, 104485552128⟩, 16,
    [⟨⟨9696315826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2017787410, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4251469771, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3587177620, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9080043355, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r19483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11491929874 104485552128 :=
  path (face J) hinv route10r19483 (by decide +kernel)

/-- Row (2,10), `t = 19532 + 177147z`: buyer `11520831250 + 104485552128z`. -/
def route10r19532 : Chain :=
  ⟨⟨11520831250, 104485552128⟩, 16,
    [⟨⟨4262161915, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4262161906, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8524323892, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2560184722, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r19532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11520831250 104485552128 :=
  path (face J) hinv route10r19532 (by decide +kernel)

/-- Row (2,10), `t = 19575 + 177147z`: buyer `11546193682 + 104485552128z`. -/
def route10r19575 : Chain :=
  ⟨⟨11546193682, 104485552128⟩, 16,
    [⟨⟨10812347803, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4271544811, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r19575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11546193682 104485552128 :=
  path (face J) hinv route10r19575 (by decide +kernel)

/-- Row (2,10), `t = 19634 + 177147z`: buyer `11580993298 + 104485552128z`. -/
def route10r19634 : Chain :=
  ⟨⟨11580993298, 104485552128⟩, 16,
    [⟨⟨6862810843, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨8568838036, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4819971403, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5422467826, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r19634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11580993298 104485552128 :=
  path (face J) hinv route10r19634 (by decide +kernel)

/-- Row (2,10), `t = 19755 + 177147z`: buyer `11652362002 + 104485552128z`. -/
def route10r19755 : Chain :=
  ⟨⟨11652362002, 104485552128⟩, 16,
    [⟨⟨9206804539, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2045956564, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3068934868, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨5826181042, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨8621644123, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r19755_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11652362002 104485552128 :=
  path (face J) hinv route10r19755 (by decide +kernel)

/-- Row (2,10), `t = 19870 + 177147z`: buyer `11720191762 + 104485552128z`. -/
def route10r19870 : Chain :=
  ⟨⟨11720191762, 104485552128⟩, 16,
    [⟨⟨4115732635, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8671831723, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r19870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11720191762 104485552128 :=
  path (face J) hinv route10r19870 (by decide +kernel)

/-- Row (2,10), `t = 20167 + 177147z`: buyer `11895369490 + 104485552128z`. -/
def route10r20167 : Chain :=
  ⟨⟨11895369490, 104485552128⟩, 16,
    [⟨⟨4400723323, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3132936820, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r20167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11895369490 104485552128 :=
  path (face J) hinv route10r20167 (by decide +kernel)

/-- Row (2,10), `t = 20212 + 177147z`: buyer `11921911570 + 104485552128z`. -/
def route10r20212 : Chain :=
  ⟨⟨11921911570, 104485552128⟩, 16,
    [⟨⟨10059112882, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2093284882, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨8821085275, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9419781979, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r20212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11921911570 104485552128 :=
  path (face J) hinv route10r20212 (by decide +kernel)

/-- Row (2,10), `t = 20259 + 177147z`: buyer `11949633298 + 104485552128z`. -/
def route10r20259 : Chain :=
  ⟨⟨11949633298, 104485552128⟩, 16,
    [⟨⟨3147228523, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4420798363, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r20259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11949633298 104485552128 :=
  path (face J) hinv route10r20259 (by decide +kernel)

/-- Row (2,10), `t = 20293 + 177147z`: buyer `11969687314 + 104485552128z`. -/
def route10r20293 : Chain :=
  ⟨⟨11969687314, 104485552128⟩, 16,
    [⟨⟨7472616859, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨4203346987, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4428217387, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨934077106, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9457530715, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r20293_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11969687314 104485552128 :=
  path (face J) hinv route10r20293 (by decide +kernel)

/-- Row (2,10), `t = 20321 + 177147z`: buyer `11986202386 + 104485552128z`. -/
def route10r20321 : Chain :=
  ⟨⟨11986202386, 104485552128⟩, 16,
    [⟨⟨10654402123, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3325745467, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨789214996, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8868654388, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r20321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11986202386 104485552128 :=
  path (face J) hinv route10r20321 (by decide +kernel)

/-- Row (2,10), `t = 20393 + 177147z`: buyer `12028669714 + 104485552128z`. -/
def route10r20393 : Chain :=
  ⟨⟨12028669714, 104485552128⟩, 16,
    [⟨⟨10692150859, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨8900076187, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r20393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12028669714 104485552128 :=
  path (face J) hinv route10r20393 (by decide +kernel)

/-- Row (2,10), `t = 20416 + 177147z`: buyer `12042235666 + 104485552128z`. -/
def route10r20416 : Chain :=
  ⟨⟨12042235666, 104485552128⟩, 16,
    [⟨⟨10160636338, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8457646987, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨704803915, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1879477138, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨8910113707, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r20416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12042235666 104485552128 :=
  path (face J) hinv route10r20416 (by decide +kernel)

/-- Row (2,10), `t = 20617 + 177147z`: buyer `12160790290 + 104485552128z`. -/
def route10r20617 : Chain :=
  ⟨⟨12160790290, 104485552128⟩, 16,
    [⟨⟨10260666802, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8997832891, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨281182258, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨948990187, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨9608525659, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r20617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12160790290 104485552128 :=
  path (face J) hinv route10r20617 (by decide +kernel)

/-- Row (2,10), `t = 20621 + 177147z`: buyer `12163149586 + 104485552128z`. -/
def route10r20621 : Chain :=
  ⟨⟨12163149586, 104485552128⟩, 16,
    [⟨⟨4499789275, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨140618260, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3374841556, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2702922130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r20621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12163149586 104485552128 :=
  path (face J) hinv route10r20621 (by decide +kernel)

/-- Row (2,10), `t = 20643 + 177147z`: buyer `12176125714 + 104485552128z`. -/
def route10r20643 : Chain :=
  ⟨⟨12176125714, 104485552128⟩, 16,
    [⟨⟨9620642539, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨2137920562, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3378442411, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨450967627, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨9009179659, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r20643_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12176125714 104485552128 :=
  path (face J) hinv route10r20643 (by decide +kernel)

/-- Row (2,10), `t = 20719 + 177147z`: buyer `12220952338 + 104485552128z`. -/
def route10r20719 : Chain :=
  ⟨⟨12220952338, 104485552128⟩, 16,
    [⟨⟨10311428530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4521173554, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4291582708, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨847720027, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨7629480379, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r20719_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12220952338 104485552128 :=
  path (face J) hinv route10r20719 (by decide +kernel)

/-- Row (2,10), `t = 20864 + 177147z`: buyer `12306476818 + 104485552128z`. -/
def route10r20864 : Chain :=
  ⟨⟨12306476818, 104485552128⟩, 16,
    [⟨⟨5840769268, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨9105627124, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3414610162, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3841436404, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2560957579, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2734772626, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r20864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12306476818 104485552128 :=
  path (face J) hinv route10r20864 (by decide +kernel)

/-- Row (2,10), `t = 20884 + 177147z`: buyer `12318273298 + 104485552128z`. -/
def route10r20884 : Chain :=
  ⟨⟨12318273298, 104485552128⟩, 16,
    [⟨⟨10253649835, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1441919476, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨608309803, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨2278588852, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r20884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12318273298 104485552128 :=
  path (face J) hinv route10r20884 (by decide +kernel)

/-- Row (2,10), `t = 20945 + 177147z`: buyer `12354252562 + 104485552128z`. -/
def route10r20945 : Chain :=
  ⟨⟨12354252562, 104485552128⟩, 16,
    [⟨⟨9140976658, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5784524308, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨4570487947, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2745389458, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r20945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12354252562 104485552128 :=
  path (face J) hinv route10r20945 (by decide +kernel)

/-- Row (2,10), `t = 21008 + 177147z`: buyer `12391411474 + 104485552128z`. -/
def route10r21008 : Chain :=
  ⟨⟨12391411474, 104485552128⟩, 16,
    [⟨⟨9168470731, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6527163250, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨2753646994, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r21008_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12391411474 104485552128 :=
  path (face J) hinv route10r21008 (by decide +kernel)

/-- Row (2,10), `t = 21051 + 177147z`: buyer `12416773906 + 104485552128z`. -/
def route10r21051 : Chain :=
  ⟨⟨12416773906, 104485552128⟩, 16,
    [⟨⟨9810784315, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨9187236523, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r21051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12416773906 104485552128 :=
  path (face J) hinv route10r21051 (by decide +kernel)

/-- Row (2,10), `t = 21140 + 177147z`: buyer `12469268242 + 104485552128z`. -/
def route10r21140 : Chain :=
  ⟨⟨12469268242, 104485552128⟩, 16,
    [⟨⟨11083793995, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3284087131, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨3892251412, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9226077364, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r21140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12469268242 104485552128 :=
  path (face J) hinv route10r21140 (by decide +kernel)

/-- Row (2,10), `t = 21350 + 177147z`: buyer `12593131282 + 104485552128z`. -/
def route10r21350 : Chain :=
  ⟨⟨12593131282, 104485552128⟩, 16,
    [⟨⟨10625454514, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2329431067, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨349809202, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨1474093099, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨2798473618, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r21350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12593131282 104485552128 :=
  path (face J) hinv route10r21350 (by decide +kernel)

/-- Row (2,10), `t = 21449 + 177147z`: buyer `12651523858 + 104485552128z`. -/
def route10r21449 : Chain :=
  ⟨⟨12651523858, 104485552128⟩, 16,
    [⟨⟨4680464626, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1170116155, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3510348562, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨8885569771, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨9360929467, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2811449746, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r21449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12651523858 104485552128 :=
  path (face J) hinv route10r21449 (by decide +kernel)

/-- Row (2,10), `t = 21575 + 177147z`: buyer `12725841682 + 104485552128z`. -/
def route10r21575 : Chain :=
  ⟨⟨12725841682, 104485552128⟩, 16,
    [⟨⟨10737428914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4707958699, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨220685563, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨588494827, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2827964818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r21575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12725841682 104485552128 :=
  path (face J) hinv route10r21575 (by decide +kernel)

/-- Row (2,10), `t = 21683 + 177147z`: buyer `12789542674 + 104485552128z`. -/
def route10r21683 : Chain :=
  ⟨⟨12789542674, 104485552128⟩, 16,
    [⟨⟨6070036852, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨9463050100, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1330741396, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2842120594, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r21683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12789542674 104485552128 :=
  path (face J) hinv route10r21683 (by decide +kernel)

/-- Row (2,10), `t = 21772 + 177147z`: buyer `12842037010 + 104485552128z`. -/
def route10r21772 : Chain :=
  ⟨⟨12842037010, 104485552128⟩, 16,
    [⟨⟨10835468722, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9501890932, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3715867, 30233088⟩, false, 9, 9⟩,
     ⟨⟨3382264891, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r21772_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12842037010 104485552128 :=
  path (face J) hinv route10r21772 (by decide +kernel)

/-- Row (2,10), `t = 21827 + 177147z`: buyer `12874477330 + 104485552128z`. -/
def route10r21827 : Chain :=
  ⟨⟨12874477330, 104485552128⟩, 16,
    [⟨⟨9525893707, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3014052427, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨446526226, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2860994962, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r21827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12874477330 104485552128 :=
  path (face J) hinv route10r21827 (by decide +kernel)

/-- Row (2,10), `t = 21834 + 177147z`: buyer `12878606098 + 104485552128z`. -/
def route10r21834 : Chain :=
  ⟨⟨12878606098, 104485552128⟩, 16,
    [⟨⟨9045056683, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18611227, 150994944⟩, true, 24, 24⟩,
     ⟨⟨595559314, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1130632084, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨7146711451, 57982058496⟩, true, 31, 31⟩], 16⟩

theorem row10r21834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12878606098 104485552128 :=
  path (face J) hinv route10r21834 (by decide +kernel)

/-- Row (2,10), `t = 21913 + 177147z`: buyer `12925202194 + 104485552128z`. -/
def route10r21913 : Chain :=
  ⟨⟨12925202194, 104485552128⟩, 16,
    [⟨⟨10905639346, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9563425291, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨336214162, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨12103710130, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨10212505435, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r21913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12925202194 104485552128 :=
  path (face J) hinv route10r21913 (by decide +kernel)

/-- Row (2,10), `t = 22187 + 177147z`: buyer `13086813970 + 104485552128z`. -/
def route10r22187 : Chain :=
  ⟨⟨13086813970, 104485552128⟩, 16,
    [⟨⟨11041999282, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2420750674, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2908180882, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r22187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13086813970 104485552128 :=
  path (face J) hinv route10r22187 (by decide +kernel)

/-- Row (2,10), `t = 22221 + 177147z`: buyer `13106867986 + 104485552128z`. -/
def route10r22221 : Chain :=
  ⟨⟨13106867986, 104485552128⟩, 16,
    [⟨⟨11058919858, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12273829723, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨3452014603, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨1212230098, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3636690292, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r22221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13106867986 104485552128 :=
  path (face J) hinv route10r22221 (by decide +kernel)

/-- Row (2,10), `t = 22259 + 177147z`: buyer `13129281298 + 104485552128z`. -/
def route10r22259 : Chain :=
  ⟨⟨13129281298, 104485552128⟩, 16,
    [⟨⟨4857212251, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2917618066, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r22259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13129281298 104485552128 :=
  path (face J) hinv route10r22259 (by decide +kernel)

/-- Row (2,10), `t = 22304 + 177147z`: buyer `13155823378 + 104485552128z`. -/
def route10r22304 : Chain :=
  ⟨⟨13155823378, 104485552128⟩, 16,
    [⟨⟨11100225970, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2775056491, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨9734063122, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6929816491, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨4619877643, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨6577911730, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨2923516306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r22304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13155823378 104485552128 :=
  path (face J) hinv route10r22304 (by decide +kernel)

/-- Row (2,10), `t = 22385 + 177147z`: buyer `13203599122 + 104485552128z`. -/
def route10r22385 : Chain :=
  ⟨⟨13203599122, 104485552128⟩, 16,
    [⟨⟨11140536754, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4884706324, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2442353428, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨193193947, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨2934133138, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r22385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13203599122 104485552128 :=
  path (face J) hinv route10r22385 (by decide +kernel)

/-- Row (2,10), `t = 22399 + 177147z`: buyer `13211856658 + 104485552128z`. -/
def route10r22399 : Chain :=
  ⟨⟨13211856658, 104485552128⟩, 16,
    [⟨⟨11147504050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3665820916, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9775522450, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r22399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13211856658 104485552128 :=
  path (face J) hinv route10r22399 (by decide +kernel)

/-- Row (2,10), `t = 22439 + 177147z`: buyer `13235449618 + 104485552128z`. -/
def route10r22439 : Chain :=
  ⟨⟨13235449618, 104485552128⟩, 16,
    [⟨⟨9792979003, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2941211026, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r22439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13235449618 104485552128 :=
  path (face J) hinv route10r22439 (by decide +kernel)

/-- Row (2,10), `t = 22511 + 177147z`: buyer `13277916946 + 104485552128z`. -/
def route10r22511 : Chain :=
  ⟨⟨13277916946, 104485552128⟩, 16,
    [⟨⟨6301823860, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨1228050100, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8095051, 63700992⟩, false, 18, 18⟩,
     ⟨⟨81962443, 644972544⟩, true, 15, 15⟩,
     ⟨⟨2950648210, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r22511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13277916946 104485552128 :=
  path (face J) hinv route10r22511 (by decide +kernel)

/-- Row (2,10), `t = 22597 + 177147z`: buyer `13328641810 + 104485552128z`. -/
def route10r22597 : Chain :=
  ⟨⟨13328641810, 104485552128⟩, 16,
    [⟨⟨6325898356, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨9861932395, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨390047131, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨3510424180, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r22597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13328641810 104485552128 :=
  path (face J) hinv route10r22597 (by decide +kernel)

/-- Row (2,10), `t = 22700 + 177147z`: buyer `13389393682 + 104485552128z`. -/
def route10r22700 : Chain :=
  ⟨⟨13389393682, 104485552128⟩, 16,
    [⟨⟨11297300914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2476720756, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2089733140, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨2975420818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r22700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13389393682 104485552128 :=
  path (face J) hinv route10r22700 (by decide +kernel)

/-- Row (2,10), `t = 22778 + 177147z`: buyer `13435399954 + 104485552128z`. -/
def route10r22778 : Chain :=
  ⟨⟨13435399954, 104485552128⟩, 16,
    [⟨⟨1048456756, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨9940923316, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r22778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13435399954 104485552128 :=
  path (face J) hinv route10r22778 (by decide +kernel)

/-- Row (2,10), `t = 22850 + 177147z`: buyer `13477867282 + 104485552128z`. -/
def route10r22850 : Chain :=
  ⟨⟨13477867282, 104485552128⟩, 16,
    [⟨⟨9972345115, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r22850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13477867282 104485552128 :=
  path (face J) hinv route10r22850 (by decide +kernel)

/-- Row (2,10), `t = 22991 + 177147z`: buyer `13561032466 + 104485552128z`. -/
def route10r22991 : Chain :=
  ⟨⟨13561032466, 104485552128⟩, 16,
    [⟨⟨2508469867, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4762173268, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3762704818, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2116521460, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨5644057204, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r22991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13561032466 104485552128 :=
  path (face J) hinv route10r22991 (by decide +kernel)

/-- Row (2,10), `t = 23078 + 177147z`: buyer `13612347154 + 104485552128z`. -/
def route10r23078 : Chain :=
  ⟨⟨13612347154, 104485552128⟩, 16,
    [⟨⟨5035923739, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3024966034, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r23078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13612347154 104485552128 :=
  path (face J) hinv route10r23078 (by decide +kernel)

/-- Row (2,10), `t = 23091 + 177147z`: buyer `13620014866 + 104485552128z`. -/
def route10r23091 : Chain :=
  ⟨⟨13620014866, 104485552128⟩, 16,
    [⟨⟨11491887538, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12754362331, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨11337210964, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨629845012, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2391442939, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r23091_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13620014866 104485552128 :=
  path (face J) hinv route10r23091 (by decide +kernel)

/-- Row (2,10), `t = 23235 + 177147z`: buyer `13704949522 + 104485552128z`. -/
def route10r23235 : Chain :=
  ⟨⟨13704949522, 104485552128⟩, 16,
    [⟨⟨10828602091, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨1267545556, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1901318356, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨42299227, 322486272⟩, true, 14, 14⟩,
     ⟨⟨2406356020, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r23235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13704949522 104485552128 :=
  path (face J) hinv route10r23235 (by decide +kernel)

/-- Row (2,10), `t = 23301 + 177147z`: buyer `13743877906 + 104485552128z`. -/
def route10r23301 : Chain :=
  ⟨⟨13743877906, 104485552128⟩, 16,
    [⟨⟨11596396978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10169167771, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12870352756, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4290117643, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨5720156875, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r23301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13743877906 104485552128 :=
  path (face J) hinv route10r23301 (by decide +kernel)

/-- Row (2,10), `t = 23452 + 177147z`: buyer `13832941330 + 104485552128z`. -/
def route10r23452 : Chain :=
  ⟨⟨13832941330, 104485552128⟩, 16,
    [⟨⟨11671544242, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6476877874, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5757224779, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨959537458, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨5117533138, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r23452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13832941330 104485552128 :=
  path (face J) hinv route10r23452 (by decide +kernel)

/-- Row (2,10), `t = 23519 + 177147z`: buyer `13872459538 + 104485552128z`. -/
def route10r23519 : Chain :=
  ⟨⟨13872459538, 104485552128⟩, 16,
    [⟨⟨11704887730, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2566076500, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1283038228, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3082768786, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r23519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13872459538 104485552128 :=
  path (face J) hinv route10r23519 (by decide +kernel)

/-- Row (2,10), `t = 23537 + 177147z`: buyer `13883076370 + 104485552128z`. -/
def route10r23537 : Chain :=
  ⟨⟨13883076370, 104485552128⟩, 16,
    [⟨⟨2568040363, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1625088043, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨3085128082, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r23537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13883076370 104485552128 :=
  path (face J) hinv route10r23537 (by decide +kernel)

/-- Row (2,10), `t = 23569 + 177147z`: buyer `13901950738 + 104485552128z`. -/
def route10r23569 : Chain :=
  ⟨⟨13901950738, 104485552128⟩, 16,
    [⟨⟨6597996148, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨5143063348, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1446486580, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3661419124, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r23569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13901950738 104485552128 :=
  path (face J) hinv route10r23569 (by decide +kernel)

/-- Row (2,10), `t = 23798 + 177147z`: buyer `14037020434 + 104485552128z`. -/
def route10r23798 : Chain :=
  ⟨⟨14037020434, 104485552128⟩, 16,
    [⟨⟨11843735986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13144864114, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2596516372, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1095405364, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨3119337874, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r23798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14037020434 104485552128 :=
  path (face J) hinv route10r23798 (by decide +kernel)

/-- Row (2,10), `t = 23805 + 177147z`: buyer `14041149202 + 104485552128z`. -/
def route10r23805 : Chain :=
  ⟨⟨14041149202, 104485552128⟩, 16,
    [⟨⟨11094241339, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨5194560187, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r23805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14041149202 104485552128 :=
  path (face J) hinv route10r23805 (by decide +kernel)

/-- Row (2,10), `t = 23850 + 177147z`: buyer `14067691282 + 104485552128z`. -/
def route10r23850 : Chain :=
  ⟨⟨14067691282, 104485552128⟩, 16,
    [⟨⟨11869614514, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1852535476, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨10408759003, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r23850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14067691282 104485552128 :=
  path (face J) hinv route10r23850 (by decide +kernel)

/-- Row (2,10), `t = 23959 + 177147z`: buyer `14131982098 + 104485552128z`. -/
def route10r23959 : Chain :=
  ⟨⟨14131982098, 104485552128⟩, 16,
    [⟨⟨11923859890, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10456328116, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5228163892, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3722003515, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r23959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14131982098 104485552128 :=
  path (face J) hinv route10r23959 (by decide +kernel)

/-- Row (2,10), `t = 23991 + 177147z`: buyer `14150856466 + 104485552128z`. -/
def route10r23991 : Chain :=
  ⟨⟨14150856466, 104485552128⟩, 16,
    [⟨⟨3312866260, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10470293362, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r23991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14150856466 104485552128 :=
  path (face J) hinv route10r23991 (by decide +kernel)

/-- Row (2,10), `t = 24023 + 177147z`: buyer `14169730834 + 104485552128z`. -/
def route10r24023 : Chain :=
  ⟨⟨14169730834, 104485552128⟩, 16,
    [⟨⟨11955710386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5242129300, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34555051, 254803968⟩, false, 20, 20⟩,
     ⟨⟨184293595, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨3148829074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r24023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14169730834 104485552128 :=
  path (face J) hinv route10r24023 (by decide +kernel)

/-- Row (2,10), `t = 24037 + 177147z`: buyer `14177988370 + 104485552128z`. -/
def route10r24037 : Chain :=
  ⟨⟨14177988370, 104485552128⟩, 16,
    [⟨⟨9957654379, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨46100251, 339738624⟩, true, 22, 22⟩,
     ⟨⟨10490368402, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r24037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14177988370 104485552128 :=
  path (face J) hinv route10r24037 (by decide +kernel)

/-- Row (2,10), `t = 24271 + 177147z`: buyer `14316007186 + 104485552128z`. -/
def route10r24271 : Chain :=
  ⟨⟨14316007186, 104485552128⟩, 16,
    [⟨⟨6794511220, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨3770471026, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨942617746, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨1986091723, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5296244626, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r24271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14316007186 104485552128 :=
  path (face J) hinv route10r24271 (by decide +kernel)

/-- Row (2,10), `t = 24324 + 177147z`: buyer `14347267858 + 104485552128z`. -/
def route10r24324 : Chain :=
  ⟨⟨14347267858, 104485552128⟩, 16,
    [⟨⟨8502084658, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨559808020, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨10615619188, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r24324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14347267858 104485552128 :=
  path (face J) hinv route10r24324 (by decide +kernel)

/-- Row (2,10), `t = 24338 + 177147z`: buyer `14355525394 + 104485552128z`. -/
def route10r24338 : Chain :=
  ⟨⟨14355525394, 104485552128⟩, 16,
    [⟨⟨12112474546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2655432244, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3983148820, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3983149396, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨995787028, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3190116754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r24338_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14355525394 104485552128 :=
  path (face J) hinv route10r24338 (by decide +kernel)

/-- Row (2,10), `t = 24445 + 177147z`: buyer `14418636562 + 104485552128z`. -/
def route10r24445 : Chain :=
  ⟨⟨14418636562, 104485552128⟩, 16,
    [⟨⟨10668425266, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨949375243, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨500082427, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨3797500987, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r24445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14418636562 104485552128 :=
  path (face J) hinv route10r24445 (by decide +kernel)

/-- Row (2,10), `t = 24632 + 177147z`: buyer `14528933650 + 104485552128z`. -/
def route10r24632 : Chain :=
  ⟨⟨14528933650, 104485552128⟩, 16,
    [⟨⟨12914607691, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨6046894027, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1007815474, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨671877163, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7653100852, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r24632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14528933650 104485552128 :=
  path (face J) hinv route10r24632 (by decide +kernel)

/-- Row (2,10), `t = 24784 + 177147z`: buyer `14618586898 + 104485552128z`. -/
def route10r24784 : Chain :=
  ⟨⟨14618586898, 104485552128⟩, 16,
    [⟨⟨12334432690, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1352046196, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1140788980, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨3850162804, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r24784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14618586898 104485552128 :=
  path (face J) hinv route10r24784 (by decide +kernel)

/-- Row (2,10), `t = 24842 + 177147z`: buyer `14652796690 + 104485552128z`. -/
def route10r24842 : Chain :=
  ⟨⟨14652796690, 104485552128⟩, 16,
    [⟨⟨12363297202, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5420840788, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨169401268, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨610533172, 4353564672⟩, true, 13, 13⟩,
     ⟨⟨3256177042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r24842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14652796690 104485552128 :=
  path (face J) hinv route10r24842 (by decide +kernel)

/-- Row (2,10), `t = 25051 + 177147z`: buyer `14776069906 + 104485552128z`. -/
def route10r25051 : Chain :=
  ⟨⟨14776069906, 104485552128⟩, 16,
    [⟨⟨10932892084, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2049917266, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1459364914, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨3459235348, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9224627698, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r25051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14776069906 104485552128 :=
  path (face J) hinv route10r25051 (by decide +kernel)

/-- Row (2,10), `t = 25148 + 177147z`: buyer `14833282834 + 104485552128z`. -/
def route10r25148 : Chain :=
  ⟨⟨14833282834, 104485552128⟩, 16,
    [⟨⟨7040015092, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨13890518164, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨81389755, 573308928⟩, true, 18, 18⟩,
     ⟨⟨12347127604, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5487612148, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3296285074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r25148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14833282834 104485552128 :=
  path (face J) hinv route10r25148 (by decide +kernel)

/-- Row (2,10), `t = 25278 + 177147z`: buyer `14909959954 + 104485552128z`. -/
def route10r25278 : Chain :=
  ⟨⟨14909959954, 104485552128⟩, 16,
    [⟨⟨12580278706, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11031958027, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2617935355, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r25278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14909959954 104485552128 :=
  path (face J) hinv route10r25278 (by decide +kernel)

/-- Row (2,10), `t = 25311 + 177147z`: buyer `14929424146 + 104485552128z`. -/
def route10r25311 : Chain :=
  ⟨⟨14929424146, 104485552128⟩, 16,
    [⟨⟨5898044107, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1553394331, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨4142384884, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5523179851, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6213577330, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r25311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14929424146 104485552128 :=
  path (face J) hinv route10r25311 (by decide +kernel)

/-- Row (2,10), `t = 25519 + 177147z`: buyer `15052107538 + 104485552128z`. -/
def route10r25519 : Chain :=
  ⟨⟨15052107538, 104485552128⟩, 16,
    [⟨⟨12700215730, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2784283444, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5161906, 35831808⟩, true, 14, 14⟩,
     ⟨⟨11137133908, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10571576212, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r25519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15052107538 104485552128 :=
  path (face J) hinv route10r25519 (by decide +kernel)

/-- Row (2,10), `t = 25580 + 177147z`: buyer `15088086802 + 104485552128z`. -/
def route10r25580 : Chain :=
  ⟨⟨15088086802, 104485552128⟩, 16,
    [⟨⟨12730573234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11163755026, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1046602036, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨697734676, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1569902923, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨3352908178, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r25580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15088086802 104485552128 :=
  path (face J) hinv route10r25580 (by decide +kernel)

/-- Row (2,10), `t = 25675 + 177147z`: buyer `15144120082 + 104485552128z`. -/
def route10r25675 : Chain :=
  ⟨⟨15144120082, 104485552128⟩, 16,
    [⟨⟨12777851314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4201955380, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1400651794, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r25675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15144120082 104485552128 :=
  path (face J) hinv route10r25675 (by decide +kernel)

/-- Row (2,10), `t = 25689 + 177147z`: buyer `15152377618 + 104485552128z`. -/
def route10r25689 : Chain :=
  ⟨⟨15152377618, 104485552128⟩, 16,
    [⟨⟨12784818610, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1773666514, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨3153184948, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6306371380, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨11211324148, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r25689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15152377618 104485552128 :=
  path (face J) hinv route10r25689 (by decide +kernel)

/-- Row (2,10), `t = 25778 + 177147z`: buyer `15204871954 + 104485552128z`. -/
def route10r25778 : Chain :=
  ⟨⟨15204871954, 104485552128⟩, 16,
    [⟨⟨11250164980, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1001143828, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨1001143819, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3378860434, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r25778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15204871954 104485552128 :=
  path (face J) hinv route10r25778 (by decide +kernel)

/-- Row (2,10), `t = 25989 + 177147z`: buyer `15329324818 + 104485552128z`. -/
def route10r25989 : Chain :=
  ⟨⟨15329324818, 104485552128⟩, 16,
    [⟨⟨12934117810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7177516507, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨8074706068, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨4037353003, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨5671124155, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r25989_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15329324818 104485552128 :=
  path (face J) hinv route10r25989 (by decide +kernel)

/-- Row (2,10), `t = 26127 + 177147z`: buyer `15410720530 + 104485552128z`. -/
def route10r26127 : Chain :=
  ⟨⟨15410720530, 104485552128⟩, 16,
    [⟨⟨12827782612, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨169116274, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨3607813810, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5701236715, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r26127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15410720530 104485552128 :=
  path (face J) hinv route10r26127 (by decide +kernel)

/-- Row (2,10), `t = 26557 + 177147z`: buyer `15664344850 + 104485552128z`. -/
def route10r26557 : Chain :=
  ⟨⟨15664344850, 104485552128⟩, 16,
    [⟨⟨7334380027, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨11590131403, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r26557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15664344850 104485552128 :=
  path (face J) hinv route10r26557 (by decide +kernel)

/-- Row (2,10), `t = 26603 + 177147z`: buyer `15691476754 + 104485552128z`. -/
def route10r26603 : Chain :=
  ⟨⟨15691476754, 104485552128⟩, 16,
    [⟨⟨11610206443, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r26603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15691476754 104485552128 :=
  path (face J) hinv route10r26603 (by decide +kernel)

/-- Row (2,10), `t = 26721 + 177147z`: buyer `15761075986 + 104485552128z`. -/
def route10r26721 : Chain :=
  ⟨⟨15761075986, 104485552128⟩, 16,
    [⟨⟨12453195835, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2915425819, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r26721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15761075986 104485552128 :=
  path (face J) hinv route10r26721 (by decide +kernel)

/-- Row (2,10), `t = 26732 + 177147z`: buyer `15767564050 + 104485552128z`. -/
def route10r26732 : Chain :=
  ⟨⟨15767564050, 104485552128⟩, 16,
    [⟨⟨13303882162, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11666503828, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14765418964, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1093734667, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3503903122, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r26732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15767564050 104485552128 :=
  path (face J) hinv route10r26732 (by decide +kernel)

/-- Row (2,10), `t = 26781 + 177147z`: buyer `15796465426 + 104485552128z`. -/
def route10r26781 : Chain :=
  ⟨⟨15796465426, 104485552128⟩, 16,
    [⟨⟨2080192978, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2340217108, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨11687888116, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r26781_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15796465426 104485552128 :=
  path (face J) hinv route10r26781 (by decide +kernel)

/-- Row (2,10), `t = 26784 + 177147z`: buyer `15798234898 + 104485552128z`. -/
def route10r26784 : Chain :=
  ⟨⟨15798234898, 104485552128⟩, 16,
    [⟨⟨11095605307, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨2465690068, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6575173579, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨11689197355, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r26784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15798234898 104485552128 :=
  path (face J) hinv route10r26784 (by decide +kernel)

/-- Row (2,10), `t = 26854 + 177147z`: buyer `15839522578 + 104485552128z`. -/
def route10r26854 : Chain :=
  ⟨⟨15839522578, 104485552128⟩, 16,
    [⟨⟨9888535963, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨7919761330, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨11719746379, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1236066994, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨12515178331, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r26854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15839522578 104485552128 :=
  path (face J) hinv route10r26854 (by decide +kernel)

/-- Row (2,10), `t = 26900 + 177147z`: buyer `15866654482 + 104485552128z`. -/
def route10r26900 : Chain :=
  ⟨⟨15866654482, 104485552128⟩, 16,
    [⟨⟨14103692875, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5869910683, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r26900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15866654482 104485552128 :=
  path (face J) hinv route10r26900 (by decide +kernel)

/-- Row (2,10), `t = 27218 + 177147z`: buyer `16054218514 + 104485552128z`. -/
def route10r27218 : Chain :=
  ⟨⟨16054218514, 104485552128⟩, 16,
    [⟨⟨11878600987, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3567604114, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r27218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16054218514 104485552128 :=
  path (face J) hinv route10r27218 (by decide +kernel)

/-- Row (2,10), `t = 27376 + 177147z`: buyer `16147410706 + 104485552128z`. -/
def route10r27376 : Chain :=
  ⟨⟨16147410706, 104485552128⟩, 16,
    [⟨⟨13624377778, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8960665780, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨11947554379, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r27376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16147410706 104485552128 :=
  path (face J) hinv route10r27376 (by decide +kernel)

/-- Row (2,10), `t = 27399 + 177147z`: buyer `16160976658 + 104485552128z`. -/
def route10r27399 : Chain :=
  ⟨⟨16160976658, 104485552128⟩, 16,
    [⟨⟨11957591899, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r27399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16160976658 104485552128 :=
  path (face J) hinv route10r27399 (by decide +kernel)

/-- Row (2,10), `t = 27425 + 177147z`: buyer `16176312082 + 104485552128z`. -/
def route10r27425 : Chain :=
  ⟨⟨16176312082, 104485552128⟩, 16,
    [⟨⟨1496117332, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨78896818, 509607936⟩, false, 21, 21⟩,
     ⟨⟨748058644, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3594736018, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r27425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16176312082 104485552128 :=
  path (face J) hinv route10r27425 (by decide +kernel)

/-- Row (2,10), `t = 27575 + 177147z`: buyer `16264785682 + 104485552128z`. -/
def route10r27575 : Chain :=
  ⟨⟨16264785682, 104485552128⟩, 16,
    [⟨⟨14457587275, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨15883579, 102036672⟩, false, 6, 6⟩,
     ⟨⟨2256450004, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1394443, 8957952⟩, true, 12, 12⟩,
     ⟨⟨6017200372, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r27575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16264785682 104485552128 :=
  path (face J) hinv route10r27575 (by decide +kernel)

/-- Row (2,10), `t = 27686 + 177147z`: buyer `16330256146 + 104485552128z`. -/
def route10r27686 : Chain :=
  ⟨⟨16330256146, 104485552128⟩, 16,
    [⟨⟨13778653618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12082842676, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1274362354, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5097448882, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3628945810, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r27686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16330256146 104485552128 :=
  path (face J) hinv route10r27686 (by decide +kernel)

/-- Row (2,10), `t = 27734 + 177147z`: buyer `16358567698 + 104485552128z`. -/
def route10r27734 : Chain :=
  ⟨⟨16358567698, 104485552128⟩, 16,
    [⟨⟨1512973819, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9077842891, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13616764372, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r27734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16358567698 104485552128 :=
  path (face J) hinv route10r27734 (by decide +kernel)

/-- Row (2,10), `t = 27873 + 177147z`: buyer `16440553234 + 104485552128z`. -/
def route10r27873 : Chain :=
  ⟨⟨16440553234, 104485552128⟩, 16,
    [⟨⟨13871716786, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12164452075, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3421251892, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4561669531, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r27873_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16440553234 104485552128 :=
  path (face J) hinv route10r27873 (by decide +kernel)

/-- Row (2,10), `t = 27945 + 177147z`: buyer `16483020562 + 104485552128z`. -/
def route10r27945 : Chain :=
  ⟨⟨16483020562, 104485552128⟩, 16,
    [⟨⟨12195873883, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10290268594, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨2572567147, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r27945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16483020562 104485552128 :=
  path (face J) hinv route10r27945 (by decide +kernel)

/-- Row (2,10), `t = 28121 + 177147z`: buyer `16586829586 + 104485552128z`. -/
def route10r28121 : Chain :=
  ⟨⟨16586829586, 104485552128⟩, 16,
    [⟨⟨13995137458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8737095412, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2301128011, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6136341364, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r28121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16586829586 104485552128 :=
  path (face J) hinv route10r28121 (by decide +kernel)

/-- Row (2,10), `t = 28179 + 177147z`: buyer `16621039378 + 104485552128z`. -/
def route10r28179 : Chain :=
  ⟨⟨16621039378, 104485552128⟩, 16,
    [⟨⟨5836743595, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨288234235, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨1945581211, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6148997362, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r28179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16621039378 104485552128 :=
  path (face J) hinv route10r28179 (by decide +kernel)

/-- Row (2,10), `t = 28271 + 177147z`: buyer `16675303186 + 104485552128z`. -/
def route10r28271 : Chain :=
  ⟨⟨16675303186, 104485552128⟩, 16,
    [⟨⟨14069787058, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6169072402, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3705622930, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r28271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16675303186 104485552128 :=
  path (face J) hinv route10r28271 (by decide +kernel)

/-- Row (2,10), `t = 28311 + 177147z`: buyer `16698896146 + 104485552128z`. -/
def route10r28311 : Chain :=
  ⟨⟨16698896146, 104485552128⟩, 16,
    [⟨⟨13900051540, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1737506260, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1954694548, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6177800683, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r28311_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16698896146 104485552128 :=
  path (face J) hinv route10r28311 (by decide +kernel)

/-- Row (2,10), `t = 28394 + 177147z`: buyer `16747851538 + 104485552128z`. -/
def route10r28394 : Chain :=
  ⟨⟨16747851538, 104485552128⟩, 16,
    [⟨⟨14886979147, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨1161733492, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6195911860, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r28394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16747851538 104485552128 :=
  path (face J) hinv route10r28394 (by decide +kernel)

/-- Row (2,10), `t = 28468 + 177147z`: buyer `16791498514 + 104485552128z`. -/
def route10r28468 : Chain :=
  ⟨⟨16791498514, 104485552128⟩, 16,
    [⟨⟨15724274779, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨3316839211, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨4858651, 30233088⟩, true, 9, 9⟩,
     ⟨⟨12424118347, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r28468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16791498514 104485552128 :=
  path (face J) hinv route10r28468 (by decide +kernel)

/-- Row (2,10), `t = 28476 + 177147z`: buyer `16796217106 + 104485552128z`. -/
def route10r28476 : Chain :=
  ⟨⟨16796217106, 104485552128⟩, 16,
    [⟨⟨14171808178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6635542555, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨12427609618, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨69120235, 429981696⟩, true, 16, 16⟩,
     ⟨⟨9320707243, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r28476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16796217106 104485552128 :=
  path (face J) hinv route10r28476 (by decide +kernel)

/-- Row (2,10), `t = 28478 + 177147z`: buyer `16797396754 + 104485552128z`. -/
def route10r28478 : Chain :=
  ⟨⟨16797396754, 104485552128⟩, 16,
    [⟨⟨776780155, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨776780146, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3732754834, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r28478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16797396754 104485552128 :=
  path (face J) hinv route10r28478 (by decide +kernel)

/-- Row (2,10), `t = 28505 + 177147z`: buyer `16813322002 + 104485552128z`. -/
def route10r28505 : Chain :=
  ⟨⟨16813322002, 104485552128⟩, 16,
    [⟨⟨14186240434, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12440265652, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨328014811, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨3736293778, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r28505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16813322002 104485552128 :=
  path (face J) hinv route10r28505 (by decide +kernel)

/-- Row (2,10), `t = 28721 + 177147z`: buyer `16940723986 + 104485552128z`. -/
def route10r28721 : Chain :=
  ⟨⟨16940723986, 104485552128⟩, 16,
    [⟨⟨12534531058, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3764605330, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r28721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16940723986 104485552128 :=
  path (face J) hinv route10r28721 (by decide +kernel)

/-- Row (2,10), `t = 28784 + 177147z`: buyer `16977882898 + 104485552128z`. -/
def route10r28784 : Chain :=
  ⟨⟨16977882898, 104485552128⟩, 16,
    [⟨⟨12562025140, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨55204210, 339738624⟩, false, 22, 22⟩,
     ⟨⟨7949406322, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨3772862866, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r28784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16977882898 104485552128 :=
  path (face J) hinv route10r28784 (by decide +kernel)

/-- Row (2,10), `t = 28857 + 177147z`: buyer `17020940050 + 104485552128z`. -/
def route10r28857 : Chain :=
  ⟨⟨17020940050, 104485552128⟩, 16,
    [⟨⟨5313044539, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨6296941675, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r28857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17020940050 104485552128 :=
  path (face J) hinv route10r28857 (by decide +kernel)

/-- Row (2,10), `t = 28890 + 177147z`: buyer `17040404242 + 104485552128z`. -/
def route10r28890 : Chain :=
  ⟨⟨17040404242, 104485552128⟩, 16,
    [⟨⟨8087535604, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨11968020532, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6304142539, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3152071252, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r28890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17040404242 104485552128 :=
  path (face J) hinv route10r28890 (by decide +kernel)

/-- Row (2,10), `t = 28903 + 177147z`: buyer `17048071954 + 104485552128z`. -/
def route10r28903 : Chain :=
  ⟨⟨17048071954, 104485552128⟩, 16,
    [⟨⟨8980054363, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨4730234356, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6306979195, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r28903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17048071954 104485552128 :=
  path (face J) hinv route10r28903 (by decide +kernel)

/-- Row (2,10), `t = 28991 + 177147z`: buyer `17099976466 + 104485552128z`. -/
def route10r28991 : Chain :=
  ⟨⟨17099976466, 104485552128⟩, 16,
    [⟨⟨14428105138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12652362802, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6326181298, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3799994770, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r28991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17099976466 104485552128 :=
  path (face J) hinv route10r28991 (by decide +kernel)

/-- Row (2,10), `t = 29054 + 177147z`: buyer `17137135378 + 104485552128z`. -/
def route10r29054 : Chain :=
  ⟨⟨17137135378, 104485552128⟩, 16,
    [⟨⟨12679856884, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨476031538, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨6770226322, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨3808252306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r29054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17137135378 104485552128 :=
  path (face J) hinv route10r29054 (by decide +kernel)

/-- Row (2,10), `t = 29063 + 177147z`: buyer `17142443794 + 104485552128z`. -/
def route10r29063 : Chain :=
  ⟨⟨17142443794, 104485552128⟩, 16,
    [⟨⟨1585473076, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6341891860, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3809431954, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r29063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17142443794 104485552128 :=
  path (face J) hinv route10r29063 (by decide +kernel)

/-- Row (2,10), `t = 29090 + 177147z`: buyer `17158369042 + 104485552128z`. -/
def route10r29090 : Chain :=
  ⟨⟨17158369042, 104485552128⟩, 16,
    [⟨⟨14477373874, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6347783890, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨892657108, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨446328532, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨3812970898, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r29090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17158369042 104485552128 :=
  path (face J) hinv route10r29090 (by decide +kernel)

/-- Row (2,10), `t = 29195 + 177147z`: buyer `17220300562 + 104485552128z`. -/
def route10r29195 : Chain :=
  ⟨⟨17220300562, 104485552128⟩, 16,
    [⟨⟨15306933835, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨12741391243, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r29195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17220300562 104485552128 :=
  path (face J) hinv route10r29195 (by decide +kernel)

/-- Row (2,10), `t = 29241 + 177147z`: buyer `17247432466 + 104485552128z`. -/
def route10r29241 : Chain :=
  ⟨⟨17247432466, 104485552128⟩, 16,
    [⟨⟨12761466292, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨672967954, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨12761466283, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r29241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17247432466 104485552128 :=
  path (face J) hinv route10r29241 (by decide +kernel)

/-- Row (2,10), `t = 29675 + 177147z`: buyer `17503416082 + 104485552128z`. -/
def route10r29675 : Chain :=
  ⟨⟨17503416082, 104485552128⟩, 16,
    [⟨⟨14768507314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3115232011, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨12950869906, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3889648018, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r29675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17503416082 104485552128 :=
  path (face J) hinv route10r29675 (by decide +kernel)

/-- Row (2,10), `t = 29787 + 177147z`: buyer `17569476370 + 104485552128z`. -/
def route10r29787 : Chain :=
  ⟨⟨17569476370, 104485552128⟩, 16,
    [⟨⟨3470513851, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨12999748267, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r29787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17569476370 104485552128 :=
  path (face J) hinv route10r29787 (by decide +kernel)

/-- Row (2,10), `t = 29808 + 177147z`: buyer `17581862674 + 104485552128z`. -/
def route10r29808 : Chain :=
  ⟨⟨17581862674, 104485552128⟩, 16,
    [⟨⟨14834696626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6504456475, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2058050683, 12230590464⟩, false, 24, 24⟩], 16⟩

theorem row10r29808_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17581862674 104485552128 :=
  path (face J) hinv route10r29808 (by decide +kernel)

/-- Row (2,10), `t = 29887 + 177147z`: buyer `17628458770 + 104485552128z`. -/
def route10r29887 : Chain :=
  ⟨⟨17628458770, 104485552128⟩, 16,
    [⟨⟨14874012082, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3260847412, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1741082356, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨5502680011, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4642886260, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r29887_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17628458770 104485552128 :=
  path (face J) hinv route10r29887 (by decide +kernel)

/-- Row (2,10), `t = 29918 + 177147z`: buyer `17646743314 + 104485552128z`. -/
def route10r29918 : Chain :=
  ⟨⟨17646743314, 104485552128⟩, 16,
    [⟨⟨1632114811, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12393871858, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨3672258283, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3921498514, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r29918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17646743314 104485552128 :=
  path (face J) hinv route10r29918 (by decide +kernel)

/-- Row (2,10), `t = 29988 + 177147z`: buyer `17688030994 + 104485552128z`. -/
def route10r29988 : Chain :=
  ⟨⟨17688030994, 104485552128⟩, 16,
    [⟨⟨14924276146, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13087467451, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11042550667, 65229815808⟩, true, 28, 28⟩], 16⟩

theorem row10r29988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17688030994 104485552128 :=
  path (face J) hinv route10r29988 (by decide +kernel)

/-- Row (2,10), `t = 30013 + 177147z`: buyer `17702776594 + 104485552128z`. -/
def route10r30013 : Chain :=
  ⟨⟨17702776594, 104485552128⟩, 16,
    [⟨⟨14936717746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1841959378, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6549188914, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2072204299, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨13987379035, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r30013_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17702776594 104485552128 :=
  path (face J) hinv route10r30013 (by decide +kernel)

/-- Row (2,10), `t = 30123 + 177147z`: buyer `17767657234 + 104485552128z`. -/
def route10r30123 : Chain :=
  ⟨⟨17767657234, 104485552128⟩, 16,
    [⟨⟨14038642747, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨13146383323, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨346633147, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1169886898, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨2464946875, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r30123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17767657234 104485552128 :=
  path (face J) hinv route10r30123 (by decide +kernel)

/-- Row (2,10), `t = 30213 + 177147z`: buyer `17820741394 + 104485552128z`. -/
def route10r30213 : Chain :=
  ⟨⟨17820741394, 104485552128⟩, 16,
    [⟨⟨15036250546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7416934075, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨9889245586, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6592830292, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r30213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17820741394 104485552128 :=
  path (face J) hinv route10r30213 (by decide +kernel)

/-- Row (2,10), `t = 30221 + 177147z`: buyer `17825459986 + 104485552128z`. -/
def route10r30221 : Chain :=
  ⟨⟨17825459986, 104485552128⟩, 16,
    [⟨⟨15844853323, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨13189151026, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨347760820, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1648643986, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨9389542708, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r30221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17825459986 104485552128 :=
  path (face J) hinv route10r30221 (by decide +kernel)

/-- Row (2,10), `t = 30229 + 177147z`: buyer `17830178578 + 104485552128z`. -/
def route10r30229 : Chain :=
  ⟨⟨17830178578, 104485552128⟩, 16,
    [⟨⟨8462369908, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨7044021163, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨4947241195, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨3298160827, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16696939060, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r30229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17830178578 104485552128 :=
  path (face J) hinv route10r30229 (by decide +kernel)

/-- Row (2,10), `t = 30310 + 177147z`: buyer `17877954322 + 104485552128z`. -/
def route10r30310 : Chain :=
  ⟨⟨17877954322, 104485552128⟩, 16,
    [⟨⟨6278129362, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨13227992731, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r30310_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17877954322 104485552128 :=
  path (face J) hinv route10r30310 (by decide +kernel)

/-- Row (2,10), `t = 30363 + 177147z`: buyer `17909214994 + 104485552128z`. -/
def route10r30363 : Chain :=
  ⟨⟨17909214994, 104485552128⟩, 16,
    [⟨⟨15110900146, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8385476059, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨1656390331, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5306434066, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6625561330, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r30363_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17909214994 104485552128 :=
  path (face J) hinv route10r30363 (by decide +kernel)

/-- Row (2,10), `t = 30373 + 177147z`: buyer `17915113234 + 104485552128z`. -/
def route10r30373 : Chain :=
  ⟨⟨17915113234, 104485552128⟩, 16,
    [⟨⟨13255486804, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3313871668, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨663522706, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨7077575602, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨4718383732, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r30373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17915113234 104485552128 :=
  path (face J) hinv route10r30373 (by decide +kernel)

/-- Row (2,10), `t = 30584 + 177147z`: buyer `18039566098 + 104485552128z`. -/
def route10r30584 : Chain :=
  ⟨⟨18039566098, 104485552128⟩, 16,
    [⟨⟨6673785067, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4008792466, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r30584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18039566098 104485552128 :=
  path (face J) hinv route10r30584 (by decide +kernel)

/-- Row (2,10), `t = 30606 + 177147z`: buyer `18052542226 + 104485552128z`. -/
def route10r30606 : Chain :=
  ⟨⟨18052542226, 104485552128⟩, 16,
    [⟨⟨5635056619, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨7513408459, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨594322354, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨13357171243, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r30606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18052542226 104485552128 :=
  path (face J) hinv route10r30606 (by decide +kernel)

/-- Row (2,10), `t = 30759 + 177147z`: buyer `18142785298 + 104485552128z`. -/
def route10r30759 : Chain :=
  ⟨⟨18142785298, 104485552128⟩, 16,
    [⟨⟨3583760059, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2516989204, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨6711971284, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r30759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18142785298 104485552128 :=
  path (face J) hinv route10r30759 (by decide +kernel)

/-- Row (2,10), `t = 30764 + 177147z`: buyer `18145734418 + 104485552128z`. -/
def route10r30764 : Chain :=
  ⟨⟨18145734418, 104485552128⟩, 16,
    [⟨⟨13426124635, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4032385426, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r30764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18145734418 104485552128 :=
  path (face J) hinv route10r30764 (by decide +kernel)

/-- Row (2,10), `t = 30801 + 177147z`: buyer `18167557906 + 104485552128z`. -/
def route10r30801 : Chain :=
  ⟨⟨18167557906, 104485552128⟩, 16,
    [⟨⟨15328876978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9569742427, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨11341916884, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1890319627, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3360567988, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r30801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18167557906 104485552128 :=
  path (face J) hinv route10r30801 (by decide +kernel)

/-- Row (2,10), `t = 31016 + 177147z`: buyer `18294370066 + 104485552128z`. -/
def route10r31016 : Chain :=
  ⟨⟨18294370066, 104485552128⟩, 16,
    [⟨⟨1903514194, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2286796276, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨13536101044, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1427634964, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨112928203, 644972544⟩, true, 15, 15⟩,
     ⟨⟨4065415570, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r31016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18294370066 104485552128 :=
  path (face J) hinv route10r31016 (by decide +kernel)

/-- Row (2,10), `t = 31250 + 177147z`: buyer `18432388882 + 104485552128z`. -/
def route10r31250 : Chain :=
  ⟨⟨18432388882, 104485552128⟩, 16,
    [⟨⟨15342999508, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5114333332, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨426194443, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨213097204, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨4096086418, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r31250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18432388882 104485552128 :=
  path (face J) hinv route10r31250 (by decide +kernel)

/-- Row (2,10), `t = 31330 + 177147z`: buyer `18479574802 + 104485552128z`. -/
def route10r31330 : Chain :=
  ⟨⟨18479574802, 104485552128⟩, 16,
    [⟨⟨15592141234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8652530674, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨11536706836, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨625906, 3538944⟩, true, 17, 17⟩,
     ⟨⟨13673134900, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r31330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18479574802 104485552128 :=
  path (face J) hinv route10r31330 (by decide +kernel)

/-- Row (2,10), `t = 31425 + 177147z`: buyer `18535608082 + 104485552128z`. -/
def route10r31425 : Chain :=
  ⟨⟨18535608082, 104485552128⟩, 16,
    [⟨⟨13714594219, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r31425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18535608082 104485552128 :=
  path (face J) hinv route10r31425 (by decide +kernel)

/-- Row (2,10), `t = 31525 + 177147z`: buyer `18594590482 + 104485552128z`. -/
def route10r31525 : Chain :=
  ⟨⟨18594590482, 104485552128⟩, 16,
    [⟨⟨15689185714, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3439558900, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15478015060, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r31525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18594590482 104485552128 :=
  path (face J) hinv route10r31525 (by decide +kernel)

/-- Row (2,10), `t = 31538 + 177147z`: buyer `18602258194 + 104485552128z`. -/
def route10r31538 : Chain :=
  ⟨⟨18602258194, 104485552128⟩, 16,
    [⟨⟨15695655346, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6881954491, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1720488619, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4354986772, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨4133835154, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r31538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18602258194 104485552128 :=
  path (face J) hinv route10r31538 (by decide +kernel)

/-- Row (2,10), `t = 31556 + 177147z`: buyer `18612875026 + 104485552128z`. -/
def route10r31556 : Chain :=
  ⟨⟨18612875026, 104485552128⟩, 16,
    [⟨⟨15493234996, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨1721470546, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7746617458, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨11619926155, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨4136194450, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r31556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18612875026 104485552128 :=
  path (face J) hinv route10r31556 (by decide +kernel)

/-- Row (2,10), `t = 31578 + 177147z`: buyer `18625851154 + 104485552128z`. -/
def route10r31578 : Chain :=
  ⟨⟨18625851154, 104485552128⟩, 16,
    [⟨⟨14716721899, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨6890682763, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨68132971, 382205952⟩, false, 19, 19⟩,
     ⟨⟨2180254996, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6890682772, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r31578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18625851154 104485552128 :=
  path (face J) hinv route10r31578 (by decide +kernel)

/-- Row (2,10), `t = 31603 + 177147z`: buyer `18640596754 + 104485552128z`. -/
def route10r31603 : Chain :=
  ⟨⟨18640596754, 104485552128⟩, 16,
    [⟨⟨6545943442, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2586051730, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨13792275892, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r31603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18640596754 104485552128 :=
  path (face J) hinv route10r31603 (by decide +kernel)

/-- Row (2,10), `t = 31675 + 177147z`: buyer `18683064082 + 104485552128z`. -/
def route10r31675 : Chain :=
  ⟨⟨18683064082, 104485552128⟩, 16,
    [⟨⟨15763835314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4920642388, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2186952148, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨13823697691, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r31675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18683064082 104485552128 :=
  path (face J) hinv route10r31675 (by decide +kernel)

/-- Row (2,10), `t = 31761 + 177147z`: buyer `18733788946 + 104485552128z`. -/
def route10r31761 : Chain :=
  ⟨⟨18733788946, 104485552128⟩, 16,
    [⟨⟨15806634418, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13861229275, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1850250772, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6930614674, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4385779579, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r31761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18733788946 104485552128 :=
  path (face J) hinv route10r31761 (by decide +kernel)

/-- Row (2,10), `t = 31770 + 177147z`: buyer `18739097362 + 104485552128z`. -/
def route10r31770 : Chain :=
  ⟨⟨18739097362, 104485552128⟩, 16,
    [⟨⟨15811113394, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5199433876, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1733144626, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r31770_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18739097362 104485552128 :=
  path (face J) hinv route10r31770 (by decide +kernel)

/-- Row (2,10), `t = 31798 + 177147z`: buyer `18755612434 + 104485552128z`. -/
def route10r31798 : Chain :=
  ⟨⟨18755612434, 104485552128⟩, 16,
    [⟨⟨15825047986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3469344148, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨243938260, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨4390888690, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r31798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18755612434 104485552128 :=
  path (face J) hinv route10r31798 (by decide +kernel)

/-- Row (2,10), `t = 31876 + 177147z`: buyer `18801618706 + 104485552128z`. -/
def route10r31876 : Chain :=
  ⟨⟨18801618706, 104485552128⟩, 16,
    [⟨⟨15863865778, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3301244434, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1100414827, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1100414836, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨13911416884, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r31876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18801618706 104485552128 :=
  path (face J) hinv route10r31876 (by decide +kernel)

/-- Row (2,10), `t = 31943 + 177147z`: buyer `18841136914 + 104485552128z`. -/
def route10r31943 : Chain :=
  ⟨⟨18841136914, 104485552128⟩, 16,
    [⟨⟨6970328308, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1742581972, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4186919314, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r31943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18841136914 104485552128 :=
  path (face J) hinv route10r31943 (by decide +kernel)

/-- Row (2,10), `t = 32139 + 177147z`: buyer `18956742418 + 104485552128z`. -/
def route10r32139 : Chain :=
  ⟨⟨18956742418, 104485552128⟩, 16,
    [⟨⟨15994751410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨876637108, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨493108372, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨4992722290, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨15779467954, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r32139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18956742418 104485552128 :=
  path (face J) hinv route10r32139 (by decide +kernel)

/-- Row (2,10), `t = 32222 + 177147z`: buyer `19005697810 + 104485552128z`. -/
def route10r32222 : Chain :=
  ⟨⟨19005697810, 104485552128⟩, 16,
    [⟨⟨7031208043, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4223488402, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r32222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19005697810 104485552128 :=
  path (face J) hinv route10r32222 (by decide +kernel)

/-- Row (2,10), `t = 32321 + 177147z`: buyer `19064090386 + 104485552128z`. -/
def route10r32321 : Chain :=
  ⟨⟨19064090386, 104485552128⟩, 16,
    [⟨⟨16085326258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5950808884, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨7052810644, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4463107003, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨627624370, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨4236464530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r32321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19064090386 104485552128 :=
  path (face J) hinv route10r32321 (by decide +kernel)

/-- Row (2,10), `t = 32366 + 177147z`: buyer `19090632466 + 104485552128z`. -/
def route10r32366 : Chain :=
  ⟨⟨19090632466, 104485552128⟩, 16,
    [⟨⟨9060593140, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨7062629842, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4242362770, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r32366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19090632466 104485552128 :=
  path (face J) hinv route10r32366 (by decide +kernel)

/-- Row (2,10), `t = 32397 + 177147z`: buyer `19108917010 + 104485552128z`. -/
def route10r32397 : Chain :=
  ⟨⟨19108917010, 104485552128⟩, 16,
    [⟨⟨11323802674, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨1988266996, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3976531732, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨41422258, 226492416⟩, false, 23, 23⟩,
     ⟨⟨7069394260, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r32397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19108917010 104485552128 :=
  path (face J) hinv route10r32397 (by decide +kernel)

/-- Row (2,10), `t = 32472 + 177147z`: buyer `19153153810 + 104485552128z`. -/
def route10r32472 : Chain :=
  ⟨⟨19153153810, 104485552128⟩, 16,
    [⟨⟨16160473522, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5978609812, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3542879890, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r32472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19153153810 104485552128 :=
  path (face J) hinv route10r32472 (by decide +kernel)

/-- Row (2,10), `t = 32494 + 177147z`: buyer `19166129938 + 104485552128z`. -/
def route10r32494 : Chain :=
  ⟨⟨19166129938, 104485552128⟩, 16,
    [⟨⟨16171422130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7976880370, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨14181120667, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r32494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19166129938 104485552128 :=
  path (face J) hinv route10r32494 (by decide +kernel)

/-- Row (2,10), `t = 32502 + 177147z`: buyer `19170848530 + 104485552128z`. -/
def route10r32502 : Chain :=
  ⟨⟨19170848530, 104485552128⟩, 16,
    [⟨⟨16175403442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10098224731, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨5984133076, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨7092305812, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨886538251, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5319229492, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r32502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19170848530 104485552128 :=
  path (face J) hinv route10r32502 (by decide +kernel)

/-- Row (2,10), `t = 32517 + 177147z`: buyer `19179695890 + 104485552128z`. -/
def route10r32517 : Chain :=
  ⟨⟨19179695890, 104485552128⟩, 16,
    [⟨⟨16182868402, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7982526475, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1122542740, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨14191158187, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r32517_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19179695890 104485552128 :=
  path (face J) hinv route10r32517 (by decide +kernel)

/-- Row (2,10), `t = 32544 + 177147z`: buyer `19195621138 + 104485552128z`. -/
def route10r32544 : Chain :=
  ⟨⟨19195621138, 104485552128⟩, 16,
    [⟨⟨16196305330, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7101470674, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨5991865876, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨140434354, 764411904⟩, true, 20, 20⟩,
     ⟨⟨7989154516, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r32544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19195621138 104485552128 :=
  path (face J) hinv route10r32544 (by decide +kernel)

/-- Row (2,10), `t = 32560 + 177147z`: buyer `19205058322 + 104485552128z`. -/
def route10r32560 : Chain :=
  ⟨⟨19205058322, 104485552128⟩, 16,
    [⟨⟨14209923988, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1332180379, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨7587183538, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5058122356, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r32560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19205058322 104485552128 :=
  path (face J) hinv route10r32560 (by decide +kernel)

/-- Row (2,10), `t = 32672 + 177147z`: buyer `19271118610 + 104485552128z`. -/
def route10r32672 : Chain :=
  ⟨⟨19271118610, 104485552128⟩, 16,
    [⟨⟨16260006322, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14258802331, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10151041906, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨4282470802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r32672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19271118610 104485552128 :=
  path (face J) hinv route10r32672 (by decide +kernel)

/-- Row (2,10), `t = 32762 + 177147z`: buyer `19324202770 + 104485552128z`. -/
def route10r32762 : Chain :=
  ⟨⟨19324202770, 104485552128⟩, 16,
    [⟨⟨7149039796, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4524001867, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1787259835, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4294267282, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r32762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19324202770 104485552128 :=
  path (face J) hinv route10r32762 (by decide +kernel)

/-- Row (2,10), `t = 32848 + 177147z`: buyer `19374927634 + 104485552128z`. -/
def route10r32848 : Chain :=
  ⟨⟨19374927634, 104485552128⟩, 16,
    [⟨⟨16347595186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7167805588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18143507890, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨15308584795, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r32848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19374927634 104485552128 :=
  path (face J) hinv route10r32848 (by decide +kernel)

/-- Row (2,10), `t = 32879 + 177147z`: buyer `19393212178 + 104485552128z`. -/
def route10r32879 : Chain :=
  ⟨⟨19393212178, 104485552128⟩, 16,
    [⟨⟨14349140011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4309602706, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r32879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19393212178 104485552128 :=
  path (face J) hinv route10r32879 (by decide +kernel)

/-- Row (2,10), `t = 32922 + 177147z`: buyer `19418574610 + 104485552128z`. -/
def route10r32922 : Chain :=
  ⟨⟨19418574610, 104485552128⟩, 16,
    [⟨⟨16384422322, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14367905803, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨336747826, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨14367905812, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r32922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19418574610 104485552128 :=
  path (face J) hinv route10r32922 (by decide +kernel)

/-- Row (2,10), `t = 32968 + 177147z`: buyer `19445706514 + 104485552128z`. -/
def route10r32968 : Chain :=
  ⟨⟨19445706514, 104485552128⟩, 16,
    [⟨⟨16407314866, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14387980843, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨505827442, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨3596995243, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14387980852, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r32968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19445706514 104485552128 :=
  path (face J) hinv route10r32968 (by decide +kernel)

/-- Row (2,10), `t = 32985 + 177147z`: buyer `19455733522 + 104485552128z`. -/
def route10r32985 : Chain :=
  ⟨⟨19455733522, 104485552128⟩, 16,
    [⟨⟨16194824875, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3416095666, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨640517995, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨3598849972, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r32985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19455733522 104485552128 :=
  path (face J) hinv route10r32985 (by decide +kernel)

/-- Row (2,10), `t = 33137 + 177147z`: buyer `19545386770 + 104485552128z`. -/
def route10r33137 : Chain :=
  ⟨⟨19545386770, 104485552128⟩, 16,
    [⟨⟨17373677131, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨677893780, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨14461734772, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8686838548, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨10295512372, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r33137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19545386770 104485552128 :=
  path (face J) hinv route10r33137 (by decide +kernel)

/-- Row (2,10), `t = 33264 + 177147z`: buyer `19620294418 + 104485552128z`. -/
def route10r33264 : Chain :=
  ⟨⟨19620294418, 104485552128⟩, 16,
    [⟨⟨16554623410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14517159355, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12248853211, 65229815808⟩, true, 28, 28⟩], 16⟩

theorem row10r33264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19620294418 104485552128 :=
  path (face J) hinv route10r33264 (by decide +kernel)

/-- Row (2,10), `t = 33436 + 177147z`: buyer `19721744146 + 104485552128z`. -/
def route10r33436 : Chain :=
  ⟨⟨19721744146, 104485552128⟩, 16,
    [⟨⟨16640221618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3648055636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨912013867, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨19259515, 102036672⟩, true, 6, 6⟩,
     ⟨⟨5194204219, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r33436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19721744146 104485552128 :=
  path (face J) hinv route10r33436 (by decide +kernel)

/-- Row (2,10), `t = 33541 + 177147z`: buyer `19783675666 + 104485552128z`. -/
def route10r33541 : Chain :=
  ⟨⟨19783675666, 104485552128⟩, 16,
    [⟨⟨7319023003, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9263138491, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r33541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19783675666 104485552128 :=
  path (face J) hinv route10r33541 (by decide +kernel)

/-- Row (2,10), `t = 33586 + 177147z`: buyer `19810217746 + 104485552128z`. -/
def route10r33586 : Chain :=
  ⟨⟨19810217746, 104485552128⟩, 16,
    [⟨⟨14657684635, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r33586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19810217746 104485552128 :=
  path (face J) hinv route10r33586 (by decide +kernel)

/-- Row (2,10), `t = 33635 + 177147z`: buyer `19839119122 + 104485552128z`. -/
def route10r33635 : Chain :=
  ⟨⟨19839119122, 104485552128⟩, 16,
    [⟨⟨16739256754, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3669767227, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1959419179, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨7837676722, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨4408693138, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r33635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19839119122 104485552128 :=
  path (face J) hinv route10r33635 (by decide +kernel)

/-- Row (2,10), `t = 33698 + 177147z`: buyer `19876278034 + 104485552128z`. -/
def route10r33698 : Chain :=
  ⟨⟨19876278034, 104485552128⟩, 16,
    [⟨⟨14706562987, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4416950674, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r33698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19876278034 104485552128 :=
  path (face J) hinv route10r33698 (by decide +kernel)

/-- Row (2,10), `t = 33829 + 177147z`: buyer `19953544978 + 104485552128z`. -/
def route10r33829 : Chain :=
  ⟨⟨19953544978, 104485552128⟩, 16,
    [⟨⟨16835803570, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16609199851, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨6228449938, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨1845466651, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r33829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19953544978 104485552128 :=
  path (face J) hinv route10r33829 (by decide +kernel)

/-- Row (2,10), `t = 33948 + 177147z`: buyer `20023734034 + 104485552128z`. -/
def route10r33948 : Chain :=
  ⟨⟨20023734034, 104485552128⟩, 16,
    [⟨⟨12500718580, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1977652747, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨14815666612, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14063308210, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨4687769467, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r33948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20023734034 104485552128 :=
  path (face J) hinv route10r33948 (by decide +kernel)

/-- Row (2,10), `t = 34000 + 177147z`: buyer `20054404882 + 104485552128z`. -/
def route10r34000 : Chain :=
  ⟨⟨20054404882, 104485552128⟩, 16,
    [⟨⟨9518008564, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨9389899675, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3709589995, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14838359986, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8346577492, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r34000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20054404882 104485552128 :=
  path (face J) hinv route10r34000 (by decide +kernel)

/-- Row (2,10), `t = 34130 + 177147z`: buyer `20131082002 + 104485552128z`. -/
def route10r34130 : Chain :=
  ⟨⟨20131082002, 104485552128⟩, 16,
    [⟨⟨16985600434, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7447546891, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨523655668, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨589112587, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨4473573778, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r34130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20131082002 104485552128 :=
  path (face J) hinv route10r34130 (by decide +kernel)

/-- Row (2,10), `t = 34132 + 177147z`: buyer `20132261650 + 104485552128z`. -/
def route10r34132 : Chain :=
  ⟨⟨20132261650, 104485552128⟩, 16,
    [⟨⟨14895966619, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r34132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20132261650 104485552128 :=
  path (face J) hinv route10r34132 (by decide +kernel)

/-- Row (2,10), `t = 34166 + 177147z`: buyer `20152315666 + 104485552128z`. -/
def route10r34166 : Chain :=
  ⟨⟨20152315666, 104485552128⟩, 16,
    [⟨⟨3727701172, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨147433492, 764411904⟩, false, 20, 20⟩,
     ⟨⟨4478292370, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r34166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20152315666 104485552128 :=
  path (face J) hinv route10r34166 (by decide +kernel)

/-- Row (2,10), `t = 34392 + 177147z`: buyer `20285615890 + 104485552128z`. -/
def route10r34392 : Chain :=
  ⟨⟨20285615890, 104485552128⟩, 16,
    [⟨⟨17115988402, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12664210123, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨3752358580, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨938089675, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12664210132, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r34392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20285615890 104485552128 :=
  path (face J) hinv route10r34392 (by decide +kernel)

/-- Row (2,10), `t = 34468 + 177147z`: buyer `20330442514 + 104485552128z`. -/
def route10r34468 : Chain :=
  ⟨⟨20330442514, 104485552128⟩, 16,
    [⟨⟨17153810866, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15042601675, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3569679892, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨11281951252, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨16063559515, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r34468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20330442514 104485552128 :=
  path (face J) hinv route10r34468 (by decide +kernel)

/-- Row (2,10), `t = 34553 + 177147z`: buyer `20380577554 + 104485552128z`. -/
def route10r34553 : Chain :=
  ⟨⟨20380577554, 104485552128⟩, 16,
    [⟨⟨7539848434, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3578482747, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨5654886283, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨4529017234, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r34553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20380577554 104485552128 :=
  path (face J) hinv route10r34553 (by decide +kernel)

/-- Row (2,10), `t = 34656 + 177147z`: buyer `20441329426 + 104485552128z`. -/
def route10r34656 : Chain :=
  ⟨⟨20441329426, 104485552128⟩, 16,
    [⟨⟨16151173867, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨11343485620, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3781161874, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r34656_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20441329426 104485552128 :=
  path (face J) hinv route10r34656 (by decide +kernel)

/-- Row (2,10), `t = 34787 + 177147z`: buyer `20518596370 + 104485552128z`. -/
def route10r34787 : Chain :=
  ⟨⟨20518596370, 104485552128⟩, 16,
    [⟨⟨17312565682, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15181817707, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨569961010, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨5693181643, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨4559688082, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r34787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20518596370 104485552128 :=
  path (face J) hinv route10r34787 (by decide +kernel)

/-- Row (2,10), `t = 34832 + 177147z`: buyer `20545138450 + 104485552128z`. -/
def route10r34832 : Chain :=
  ⟨⟨20545138450, 104485552128⟩, 16,
    [⟨⟨6413114395, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1900182043, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨17101638388, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨4565586322, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r34832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20545138450 104485552128 :=
  path (face J) hinv route10r34832 (by decide +kernel)

/-- Row (2,10), `t = 35046 + 177147z`: buyer `20671360786 + 104485552128z`. -/
def route10r35046 : Chain :=
  ⟨⟨20671360786, 104485552128⟩, 16,
    [⟨⟨17441460658, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5735568340, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3823712299, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1911856114, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r35046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20671360786 104485552128 :=
  path (face J) hinv route10r35046 (by decide +kernel)

/-- Row (2,10), `t = 35129 + 177147z`: buyer `20720316178 + 104485552128z`. -/
def route10r35129 : Chain :=
  ⟨⟨20720316178, 104485552128⟩, 16,
    [⟨⟨17482766770, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15331071259, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4311863794, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4604514706, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r35129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20720316178 104485552128 :=
  path (face J) hinv route10r35129 (by decide +kernel)

/-- Row (2,10), `t = 35273 + 177147z`: buyer `20805250834 + 104485552128z`. -/
def route10r35273 : Chain :=
  ⟨⟨20805250834, 104485552128⟩, 16,
    [⟨⟨17554430386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3848478715, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4623389074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r35273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20805250834 104485552128 :=
  path (face J) hinv route10r35273 (by decide +kernel)

/-- Row (2,10), `t = 35316 + 177147z`: buyer `20830613266 + 104485552128z`. -/
def route10r35316 : Chain :=
  ⟨⟨20830613266, 104485552128⟩, 16,
    [⟨⟨17575829938, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17339265739, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨7706340244, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7706341396, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17339265748, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r35316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20830613266 104485552128 :=
  path (face J) hinv route10r35316 (by decide +kernel)

/-- Row (2,10), `t = 35467 + 177147z`: buyer `20919676690 + 104485552128z`. -/
def route10r35467 : Chain :=
  ⟨⟨20919676690, 104485552128⟩, 16,
    [⟨⟨19590076756, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4353350356, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2066140891, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨387401419, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1934822395, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r35467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20919676690 104485552128 :=
  path (face J) hinv route10r35467 (by decide +kernel)

/-- Row (2,10), `t = 35471 + 177147z`: buyer `20922035986 + 104485552128z`. -/
def route10r35471 : Chain :=
  ⟨⟨20922035986, 104485552128⟩, 16,
    [⟨⟨9929794420, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15480324811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7740162514, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4649341330, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r35471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20922035986 104485552128 :=
  path (face J) hinv route10r35471 (by decide +kernel)

/-- Row (2,10), `t = 35480 + 177147z`: buyer `20927344402 + 104485552128z`. -/
def route10r35480 : Chain :=
  ⟨⟨20927344402, 104485552128⟩, 16,
    [⟨⟨11613189403, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨581315122, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨7742126260, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨688966066, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨4650520978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r35480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20927344402 104485552128 :=
  path (face J) hinv route10r35480 (by decide +kernel)

/-- Row (2,10), `t = 35543 + 177147z`: buyer `20964503314 + 104485552128z`. -/
def route10r35543 : Chain :=
  ⟨⟨20964503314, 104485552128⟩, 16,
    [⟨⟨15511746619, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4908013579, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨4658778514, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r35543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20964503314 104485552128 :=
  path (face J) hinv route10r35543 (by decide +kernel)

/-- Row (2,10), `t = 35633 + 177147z`: buyer `21017587474 + 104485552128z`. -/
def route10r35633 : Chain :=
  ⟨⟨21017587474, 104485552128⟩, 16,
    [⟨⟨17733589426, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3740679019, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨7775511931, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14415355, 71663616⟩, true, 15, 15⟩,
     ⟨⟨182238571, 905969664⟩, true, 25, 25⟩,
     ⟨⟨6560588107, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4670574994, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r35633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21017587474 104485552128 :=
  path (face J) hinv route10r35633 (by decide +kernel)

/-- Row (2,10), `t = 35826 + 177147z`: buyer `21131423506 + 104485552128z`. -/
def route10r35826 : Chain :=
  ⟨⟨21131423506, 104485552128⟩, 16,
    [⟨⟨12522325042, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨9894182644, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2782738891, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨7817625874, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r35826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21131423506 104485552128 :=
  path (face J) hinv route10r35826 (by decide +kernel)

/-- Row (2,10), `t = 35926 + 177147z`: buyer `21190405906 + 104485552128z`. -/
def route10r35926 : Chain :=
  ⟨⟨21190405906, 104485552128⟩, 16,
    [⟨⟨17879404978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3919723282, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3720674836, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨17638754779, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r35926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21190405906 104485552128 :=
  path (face J) hinv route10r35926 (by decide +kernel)

/-- Row (2,10), `t = 35948 + 177147z`: buyer `21203382034 + 104485552128z`. -/
def route10r35948 : Chain :=
  ⟨⟨21203382034, 104485552128⟩, 16,
    [⟨⟨17890353586, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15688494235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨15688494226, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8824778011, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨4711862674, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r35948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21203382034 104485552128 :=
  path (face J) hinv route10r35948 (by decide +kernel)

/-- Row (2,10), `t = 36090 + 177147z`: buyer `21287137042 + 104485552128z`. -/
def route10r36090 : Chain :=
  ⟨⟨21287137042, 104485552128⟩, 16,
    [⟨⟨17961021874, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8409733147, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2491772779, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨934414795, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨7875232075, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨7875232507, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r36090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21287137042 104485552128 :=
  path (face J) hinv route10r36090 (by decide +kernel)

/-- Row (2,10), `t = 36109 + 177147z`: buyer `21298343698 + 104485552128z`. -/
def route10r36109 : Chain :=
  ⟨⟨21298343698, 104485552128⟩, 16,
    [⟨⟨15758756875, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1246542292, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨5609440315, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r36109_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21298343698 104485552128 :=
  path (face J) hinv route10r36109 (by decide +kernel)

/-- Row (2,10), `t = 36135 + 177147z`: buyer `21313679122 + 104485552128z`. -/
def route10r36135 : Chain :=
  ⟨⟨21313679122, 104485552128⟩, 16,
    [⟨⟨15770103643, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19959037426, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4435341643, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨14969277874, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨4989759355, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r36135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21313679122 104485552128 :=
  path (face J) hinv route10r36135 (by decide +kernel)

/-- Row (2,10), `t = 36213 + 177147z`: buyer `21359685394 + 104485552128z`. -/
def route10r36213 : Chain :=
  ⟨⟨21359685394, 104485552128⟩, 16,
    [⟨⟨18022234546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7902071956, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13334745268, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨8889830164, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨3750397435, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r36213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21359685394 104485552128 :=
  path (face J) hinv route10r36213 (by decide +kernel)

/-- Row (2,10), `t = 36227 + 177147z`: buyer `21367942930 + 104485552128z`. -/
def route10r36227 : Chain :=
  ⟨⟨21367942930, 104485552128⟩, 16,
    [⟨⟨15810253714, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1875923659, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨4748431762, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r36227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21367942930 104485552128 :=
  path (face J) hinv route10r36227 (by decide +kernel)

/-- Row (2,10), `t = 36290 + 177147z`: buyer `21405101842 + 104485552128z`. -/
def route10r36290 : Chain :=
  ⟨⟨21405101842, 104485552128⟩, 16,
    [⟨⟨10159062004, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15837747787, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26099803, 127401984⟩, false, 19, 19⟩,
     ⟨⟨1484788843, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4756689298, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r36290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21405101842 104485552128 :=
  path (face J) hinv route10r36290 (by decide +kernel)

/-- Row (2,10), `t = 36308 + 177147z`: buyer `21415718674 + 104485552128z`. -/
def route10r36308 : Chain :=
  ⟨⟨21415718674, 104485552128⟩, 16,
    [⟨⟨7922801620, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1980700372, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5013647794, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨4759048594, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r36308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21415718674 104485552128 :=
  path (face J) hinv route10r36308 (by decide +kernel)

/-- Row (2,10), `t = 36520 + 177147z`: buyer `21540761362 + 104485552128z`. -/
def route10r36520 : Chain :=
  ⟨⟨21540761362, 104485552128⟩, 16,
    [⟨⟨15938122987, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r36520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21540761362 104485552128 :=
  path (face J) hinv route10r36520 (by decide +kernel)

/-- Row (2,10), `t = 36587 + 177147z`: buyer `21580279570 + 104485552128z`. -/
def route10r36587 : Chain :=
  ⟨⟨21580279570, 104485552128⟩, 16,
    [⟨⟨18208360882, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7983681355, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3991840660, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2993880466, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4795617682, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r36587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21580279570 104485552128 :=
  path (face J) hinv route10r36587 (by decide +kernel)

/-- Row (2,10), `t = 36747 + 177147z`: buyer `21674651410 + 104485552128z`. -/
def route10r36747 : Chain :=
  ⟨⟨21674651410, 104485552128⟩, 16,
    [⟨⟨18287987122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12027891700, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨16037188939, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r36747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21674651410 104485552128 :=
  path (face J) hinv route10r36747 (by decide +kernel)

/-- Row (2,10), `t = 36909 + 177147z`: buyer `21770202898 + 104485552128z`. -/
def route10r36909 : Chain :=
  ⟨⟨21770202898, 104485552128⟩, 16,
    [⟨⟨10332342388, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15289909300, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨2013485995, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8053943995, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r36909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21770202898 104485552128 :=
  path (face J) hinv route10r36909 (by decide +kernel)

/-- Row (2,10), `t = 37181 + 177147z`: buyer `21930635026 + 104485552128z`. -/
def route10r37181 : Chain :=
  ⟨⟨21930635026, 104485552128⟩, 16,
    [⟨⟨18503973298, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16226592562, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2028324043, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4873474450, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r37181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21930635026 104485552128 :=
  path (face J) hinv route10r37181 (by decide +kernel)

/-- Row (2,10), `t = 37204 + 177147z`: buyer `21944200978 + 104485552128z`. -/
def route10r37204 : Chain :=
  ⟨⟨21944200978, 104485552128⟩, 16,
    [⟨⟨16236630091, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12177472564, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨20549484955, 97844723712⟩, true, 27, 27⟩], 16⟩

theorem row10r37204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21944200978 104485552128 :=
  path (face J) hinv route10r37204 (by decide +kernel)

/-- Row (2,10), `t = 37230 + 177147z`: buyer `21959536402 + 104485552128z`. -/
def route10r37230 : Chain :=
  ⟨⟨21959536402, 104485552128⟩, 16,
    [⟨⟨2891790802, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨16247976850, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r37230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21959536402 104485552128 :=
  path (face J) hinv route10r37230 (by decide +kernel)

/-- Row (2,10), `t = 37474 + 177147z`: buyer `22103453458 + 104485552128z`. -/
def route10r37474 : Chain :=
  ⟨⟨22103453458, 104485552128⟩, 16,
    [⟨⟨9199384786, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16354461835, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r37474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22103453458 104485552128 :=
  path (face J) hinv route10r37474 (by decide +kernel)

/-- Row (2,10), `t = 37492 + 177147z`: buyer `22114070290 + 104485552128z`. -/
def route10r37492 : Chain :=
  ⟨⟨22114070290, 104485552128⟩, 16,
    [⟨⟨10354278907, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9203803147, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13805705332, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨8181158644, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r37492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22114070290 104485552128 :=
  path (face J) hinv route10r37492 (by decide +kernel)

/-- Row (2,10), `t = 37494 + 177147z`: buyer `22115249938 + 104485552128z`. -/
def route10r37494 : Chain :=
  ⟨⟨22115249938, 104485552128⟩, 16,
    [⟨⟨18659742130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16363190107, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨383512267, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨4602147220, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r37494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22115249938 104485552128 :=
  path (face J) hinv route10r37494 (by decide +kernel)

/-- Row (2,10), `t = 37511 + 177147z`: buyer `22125276946 + 104485552128z`. -/
def route10r37511 : Chain :=
  ⟨⟨22125276946, 104485552128⟩, 16,
    [⟨⟨19666912843, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨16370609140, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11654466868, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r37511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22125276946 104485552128 :=
  path (face J) hinv route10r37511 (by decide +kernel)

/-- Row (2,10), `t = 37514 + 177147z`: buyer `22127046418 + 104485552128z`. -/
def route10r37514 : Chain :=
  ⟨⟨22127046418, 104485552128⟩, 16,
    [⟨⟨18669695410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3938138875, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨16371918388, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4604602132, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨26980084, 127401984⟩, false, 19, 19⟩,
     ⟨⟨8185958731, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4917121426, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r37514_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22127046418 104485552128 :=
  path (face J) hinv route10r37514 (by decide +kernel)

/-- Row (2,10), `t = 37636 + 177147z`: buyer `22199004946 + 104485552128z`. -/
def route10r37636 : Chain :=
  ⟨⟨22199004946, 104485552128⟩, 16,
    [⟨⟨10535855860, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨5846651506, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨8212580443, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r37636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22199004946 104485552128 :=
  path (face J) hinv route10r37636 (by decide +kernel)

/-- Row (2,10), `t = 37728 + 177147z`: buyer `22253268754 + 104485552128z`. -/
def route10r37728 : Chain :=
  ⟨⟨22253268754, 104485552128⟩, 16,
    [⟨⟨18776195506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6946303060, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨289429291, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨1465235803, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8232655483, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r37728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22253268754 104485552128 :=
  path (face J) hinv route10r37728 (by decide +kernel)

/-- Row (2,10), `t = 37744 + 177147z`: buyer `22262705938 + 104485552128z`. -/
def route10r37744 : Chain :=
  ⟨⟨22262705938, 104485552128⟩, 16,
    [⟨⟨18784158130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16472293579, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨193034674, 905969664⟩, true, 25, 25⟩,
     ⟨⟨16472293588, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r37744_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22262705938 104485552128 :=
  path (face J) hinv route10r37744 (by decide +kernel)

/-- Row (2,10), `t = 37750 + 177147z`: buyer `22266244882 + 104485552128z`. -/
def route10r37750 : Chain :=
  ⟨⟨22266244882, 104485552128⟩, 16,
    [⟨⟨18787144114, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5864360788, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨386130772, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨16474912084, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18534276082, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r37750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22266244882 104485552128 :=
  path (face J) hinv route10r37750 (by decide +kernel)

/-- Row (2,10), `t = 37862 + 177147z`: buyer `22332305170 + 104485552128z`. -/
def route10r37862 : Chain :=
  ⟨⟨22332305170, 104485552128⟩, 16,
    [⟨⟨19850937931, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨16523790427, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r37862_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22332305170 104485552128 :=
  path (face J) hinv route10r37862 (by decide +kernel)

/-- Row (2,10), `t = 37865 + 177147z`: buyer `22334074642 + 104485552128z`. -/
def route10r37865 : Chain :=
  ⟨⟨22334074642, 104485552128⟩, 16,
    [⟨⟨16525099666, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1960741810, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1307161234, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4131274708, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4963127698, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r37865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22334074642 104485552128 :=
  path (face J) hinv route10r37865 (by decide +kernel)

/-- Row (2,10), `t = 37915 + 177147z`: buyer `22363565842 + 104485552128z`. -/
def route10r37915 : Chain :=
  ⟨⟨22363565842, 104485552128⟩, 16,
    [⟨⟨18869258674, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8273460178, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10471098043, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r37915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22363565842 104485552128 :=
  path (face J) hinv route10r37915 (by decide +kernel)

/-- Row (2,10), `t = 37926 + 177147z`: buyer `22370053906 + 104485552128z`. -/
def route10r37926 : Chain :=
  ⟨⟨22370053906, 104485552128⟩, 16,
    [⟨⟨18874732978, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2618533972, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4137930226, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨18620686027, 86973087744⟩, true, 30, 30⟩], 16⟩

theorem row10r37926_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22370053906 104485552128 :=
  path (face J) hinv route10r37926 (by decide +kernel)

/-- Row (2,10), `t = 37969 + 177147z`: buyer `22395416338 + 104485552128z`. -/
def route10r37969 : Chain :=
  ⟨⟨22395416338, 104485552128⟩, 16,
    [⟨⟨18896132530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9320898772, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16570486612, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨6990674059, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨10486011124, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r37969_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22395416338 104485552128 :=
  path (face J) hinv route10r37969 (by decide +kernel)

/-- Row (2,10), `t = 38099 + 177147z`: buyer `22472093458 + 104485552128z`. -/
def route10r38099 : Chain :=
  ⟨⟨22472093458, 104485552128⟩, 16,
    [⟨⟨8313610258, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3745348939, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨1972858699, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨986429332, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨4993798546, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r38099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22472093458 104485552128 :=
  path (face J) hinv route10r38099 (by decide +kernel)

/-- Row (2,10), `t = 38149 + 177147z`: buyer `22501584658 + 104485552128z`. -/
def route10r38149 : Chain :=
  ⟨⟨22501584658, 104485552128⟩, 16,
    [⟨⟨18985712050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16649041204, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5926343284, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r38149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22501584658 104485552128 :=
  path (face J) hinv route10r38149 (by decide +kernel)

/-- Row (2,10), `t = 38166 + 177147z`: buyer `22511611666 + 104485552128z`. -/
def route10r38166 : Chain :=
  ⟨⟨22511611666, 104485552128⟩, 16,
    [⟨⟨18994172338, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4164115060, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1756736020, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨3513472084, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r38166_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22511611666 104485552128 :=
  path (face J) hinv route10r38166 (by decide +kernel)

/-- Row (2,10), `t = 38270 + 177147z`: buyer `22572953362 + 104485552128z`. -/
def route10r38270 : Chain :=
  ⟨⟨22572953362, 104485552128⟩, 16,
    [⟨⟨10713335284, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨21138275476, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨8350923691, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20064847636, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨521932699, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5016211858, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r38270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22572953362 104485552128 :=
  path (face J) hinv route10r38270 (by decide +kernel)

/-- Row (2,10), `t = 38400 + 177147z`: buyer `22649630482 + 104485552128z`. -/
def route10r38400 : Chain :=
  ⟨⟨22649630482, 104485552128⟩, 16,
    [⟨⟨19110625714, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8379290548, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨883753300, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨3976889851, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r38400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22649630482 104485552128 :=
  path (face J) hinv route10r38400 (by decide +kernel)

/-- Row (2,10), `t = 38549 + 177147z`: buyer `22737514258 + 104485552128z`. -/
def route10r38549 : Chain :=
  ⟨⟨22737514258, 104485552128⟩, 16,
    [⟨⟨10791437428, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨4205901691, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5052780946, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r38549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22737514258 104485552128 :=
  path (face J) hinv route10r38549 (by decide +kernel)

/-- Row (2,10), `t = 38609 + 177147z`: buyer `22772903698 + 104485552128z`. -/
def route10r38609 : Chain :=
  ⟨⟨22772903698, 104485552128⟩, 16,
    [⟨⟨20242581067, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5331379348, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2369501947, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨9478007794, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨16849791604, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r38609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22772903698 104485552128 :=
  path (face J) hinv route10r38609 (by decide +kernel)

/-- Row (2,10), `t = 38684 + 177147z`: buyer `22817140498 + 104485552128z`. -/
def route10r38684 : Chain :=
  ⟨⟨22817140498, 104485552128⟩, 16,
    [⟨⟨16882522642, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5070475666, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r38684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22817140498 104485552128 :=
  path (face J) hinv route10r38684 (by decide +kernel)

/-- Row (2,10), `t = 38868 + 177147z`: buyer `22925668114 + 104485552128z`. -/
def route10r38868 : Chain :=
  ⟨⟨22925668114, 104485552128⟩, 16,
    [⟨⟨18114108139, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨4025357362, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2120352850, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r38868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22925668114 104485552128 :=
  path (face J) hinv route10r38868 (by decide +kernel)

/-- Row (2,10), `t = 39035 + 177147z`: buyer `23024168722 + 104485552128z`. -/
def route10r39035 : Chain :=
  ⟨⟨23024168722, 104485552128⟩, 16,
    [⟨⟨14373875179, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨8517851956, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6388389298, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9582583339, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5116481938, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r39035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23024168722 104485552128 :=
  path (face J) hinv route10r39035 (by decide +kernel)

/-- Row (2,10), `t = 39107 + 177147z`: buyer `23066636050 + 104485552128z`. -/
def route10r39107 : Chain :=
  ⟨⟨23066636050, 104485552128⟩, 16,
    [⟨⟨19462474162, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21600580978, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4266781426, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5125919122, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r39107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23066636050 104485552128 :=
  path (face J) hinv route10r39107 (by decide +kernel)

/-- Row (2,10), `t = 39158 + 177147z`: buyer `23096717074 + 104485552128z`. -/
def route10r39158 : Chain :=
  ⟨⟨23096717074, 104485552128⟩, 16,
    [⟨⟨20530415179, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨17089382827, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r39158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23096717074 104485552128 :=
  path (face J) hinv route10r39158 (by decide +kernel)

/-- Row (2,10), `t = 39224 + 177147z`: buyer `23135645458 + 104485552128z`. -/
def route10r39224 : Chain :=
  ⟨⟨23135645458, 104485552128⟩, 16,
    [⟨⟨10980394228, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨17118186139, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨642656818, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨2285002027, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨9140008114, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨5141254546, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r39224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23135645458 104485552128 :=
  path (face J) hinv route10r39224 (by decide +kernel)

/-- Row (2,10), `t = 39276 + 177147z`: buyer `23166316306 + 104485552128z`. -/
def route10r39276 : Chain :=
  ⟨⟨23166316306, 104485552128⟩, 16,
    [⟨⟨18304249915, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4285219915, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2142609931, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2033805547, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨17140879666, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r39276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23166316306 104485552128 :=
  path (face J) hinv route10r39276 (by decide +kernel)

/-- Row (2,10), `t = 39317 + 177147z`: buyer `23190499090 + 104485552128z`. -/
def route10r39317 : Chain :=
  ⟨⟨23190499090, 104485552128⟩, 16,
    [⟨⟨13742517979, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨2714571451, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨8579386315, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9651809611, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨10858285810, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r39317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23190499090 104485552128 :=
  path (face J) hinv route10r39317 (by decide +kernel)

/-- Row (2,10), `t = 39382 + 177147z`: buyer `23228837650 + 104485552128z`. -/
def route10r39382 : Chain :=
  ⟨⟨23228837650, 104485552128⟩, 16,
    [⟨⟨19599331762, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17187139531, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7250824468, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨17187139540, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r39382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23228837650 104485552128 :=
  path (face J) hinv route10r39382 (by decide +kernel)

/-- Row (2,10), `t = 39501 + 177147z`: buyer `23299026706 + 104485552128z`. -/
def route10r39501 : Chain :=
  ⟨⟨23299026706, 104485552128⟩, 16,
    [⟨⟨12272738347, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨12929303764, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨9696978667, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8619536395, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r39501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23299026706 104485552128 :=
  path (face J) hinv route10r39501 (by decide +kernel)

/-- Row (2,10), `t = 39503 + 177147z`: buyer `23300206354 + 104485552128z`. -/
def route10r39503 : Chain :=
  ⟨⟨23300206354, 104485552128⟩, 16,
    [⟨⟨17239945618, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨143828434, 644972544⟩, false, 15, 15⟩,
     ⟨⟨909137746, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2727413236, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨5177823634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r39503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23300206354 104485552128 :=
  path (face J) hinv route10r39503 (by decide +kernel)

/-- Row (2,10), `t = 39733 + 177147z`: buyer `23435865874 + 104485552128z`. -/
def route10r39733 : Chain :=
  ⟨⟨23435865874, 104485552128⟩, 16,
    [⟨⟨10973171764, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨4335080203, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3657723922, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r39733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23435865874 104485552128 :=
  path (face J) hinv route10r39733 (by decide +kernel)

/-- Row (2,10), `t = 39825 + 177147z`: buyer `23490129682 + 104485552128z`. -/
def route10r39825 : Chain :=
  ⟨⟨23490129682, 104485552128⟩, 16,
    [⟨⟨11148635764, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨16497868852, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨407354770, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨4345117723, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r39825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23490129682 104485552128 :=
  path (face J) hinv route10r39825 (by decide +kernel)

/-- Row (2,10), `t = 39971 + 177147z`: buyer `23576243986 + 104485552128z`. -/
def route10r39971 : Chain :=
  ⟨⟨23576243986, 104485552128⟩, 16,
    [⟨⟨11189506420, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨17444187316, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨344965618, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨654895666, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨22077799579, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r39971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23576243986 104485552128 :=
  path (face J) hinv route10r39971 (by decide +kernel)

/-- Row (2,10), `t = 40023 + 177147z`: buyer `23606914834 + 104485552128z`. -/
def route10r40023 : Chain :=
  ⟨⟨23606914834, 104485552128⟩, 16,
    [⟨⟨19918334386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4912560235, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨19650240946, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨17466880843, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r40023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23606914834 104485552128 :=
  path (face J) hinv route10r40023 (by decide +kernel)

/-- Row (2,10), `t = 40201 + 177147z`: buyer `23711903506 + 104485552128z`. -/
def route10r40201 : Chain :=
  ⟨⟨23711903506, 104485552128⟩, 16,
    [⟨⟨20006918578, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17544562507, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17544562516, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r40201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23711903506 104485552128 :=
  path (face J) hinv route10r40201 (by decide +kernel)

/-- Row (2,10), `t = 40547 + 177147z`: buyer `23915982610 + 104485552128z`. -/
def route10r40547 : Chain :=
  ⟨⟨23915982610, 104485552128⟩, 16,
    [⟨⟨8847780859, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5314662802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r40547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23915982610 104485552128 :=
  path (face J) hinv route10r40547 (by decide +kernel)

/-- Row (2,10), `t = 40560 + 177147z`: buyer `23923650322 + 104485552128z`. -/
def route10r40560 : Chain :=
  ⟨⟨23923650322, 104485552128⟩, 16,
    [⟨⟨20185579954, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2800390708, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨49225618, 214990848⟩, false, 15, 15⟩,
     ⟨⟨17701235083, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22403125675, 97844723712⟩, true, 27, 27⟩], 16⟩

theorem row10r40560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23923650322 104485552128 :=
  path (face J) hinv route10r40560 (by decide +kernel)

/-- Row (2,10), `t = 40673 + 177147z`: buyer `23990300434 + 104485552128z`. -/
def route10r40673 : Chain :=
  ⟨⟨23990300434, 104485552128⟩, 16,
    [⟨⟨20241815986, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8875274932, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨197451028, 859963392⟩, false, 17, 17⟩,
     ⟨⟨5331177874, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r40673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23990300434 104485552128 :=
  path (face J) hinv route10r40673 (by decide +kernel)

/-- Row (2,10), `t = 40731 + 177147z`: buyer `24024510226 + 104485552128z`. -/
def route10r40731 : Chain :=
  ⟨⟨24024510226, 104485552128⟩, 16,
    [⟨⟨18982329067, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨7118373394, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨8887930930, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨74149723, 322486272⟩, true, 14, 14⟩,
     ⟨⟨4218295348, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r40731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24024510226 104485552128 :=
  path (face J) hinv route10r40731 (by decide +kernel)

/-- Row (2,10), `t = 40747 + 177147z`: buyer `24033947410 + 104485552128z`. -/
def route10r40747 : Chain :=
  ⟨⟨24033947410, 104485552128⟩, 16,
    [⟨⟨20278643122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17782844491, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13337133490, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨20862802, 90699264⟩, true, 9, 9⟩,
     ⟨⟨17782844500, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r40747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24033947410 104485552128 :=
  path (face J) hinv route10r40747 (by decide +kernel)

/-- Row (2,10), `t = 40822 + 177147z`: buyer `24078184210 + 104485552128z`. -/
def route10r40822 : Chain :=
  ⟨⟨24078184210, 104485552128⟩, 16,
    [⟨⟨20315967922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4453893883, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9512369074, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨6341579380, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r40822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24078184210 104485552128 :=
  path (face J) hinv route10r40822 (by decide +kernel)

/-- Row (2,10), `t = 40977 + 177147z`: buyer `24169606930 + 104485552128z`. -/
def route10r40977 : Chain :=
  ⟨⟨24169606930, 104485552128⟩, 16,
    [⟨⟨20393105842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16975087435, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6706207378, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨17883219691, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r40977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24169606930 104485552128 :=
  path (face J) hinv route10r40977 (by decide +kernel)

/-- Row (2,10), `t = 41194 + 177147z`: buyer `24297598738 + 104485552128z`. -/
def route10r41194 : Chain :=
  ⟨⟨24297598738, 104485552128⟩, 16,
    [⟨⟨20501098930, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4266245044, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2247240187, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨19198102708, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨8988960754, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r41194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24297598738 104485552128 :=
  path (face J) hinv route10r41194 (by decide +kernel)

/-- Row (2,10), `t = 41319 + 177147z`: buyer `24371326738 + 104485552128z`. -/
def route10r41319 : Chain :=
  ⟨⟨24371326738, 104485552128⟩, 16,
    [⟨⟨12837571282, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1805283442, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨7607449531, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨10143266194, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨18032473243, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r41319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24371326738 104485552128 :=
  path (face J) hinv route10r41319 (by decide +kernel)

/-- Row (2,10), `t = 41434 + 177147z`: buyer `24439156498 + 104485552128z`. -/
def route10r41434 : Chain :=
  ⟨⟨24439156498, 104485552128⟩, 16,
    [⟨⟨18082660843, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19309950811, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r41434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24439156498 104485552128 :=
  path (face J) hinv route10r41434 (by decide +kernel)

/-- Row (2,10), `t = 41544 + 177147z`: buyer `24504037138 + 104485552128z`. -/
def route10r41544 : Chain :=
  ⟨⟨24504037138, 104485552128⟩, 16,
    [⟨⟨19361214523, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨9065333179, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7648874875, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r41544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24504037138 104485552128 :=
  path (face J) hinv route10r41544 (by decide +kernel)

/-- Row (2,10), `t = 41717 + 177147z`: buyer `24606076690 + 104485552128z`. -/
def route10r41717 : Chain :=
  ⟨⟨24606076690, 104485552128⟩, 16,
    [⟨⟨20481936724, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨142235668, 603979776⟩, false, 26, 26⟩,
     ⟨⟨640060507, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5468017042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r41717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24606076690 104485552128 :=
  path (face J) hinv route10r41717 (by decide +kernel)

/-- Row (2,10), `t = 41736 + 177147z`: buyer `24617283346 + 104485552128z`. -/
def route10r41736 : Chain :=
  ⟨⟨24617283346, 104485552128⟩, 16,
    [⟨⟨20770832818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12967128667, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨1138403611, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨151958539, 644972544⟩, true, 15, 15⟩,
     ⟨⟨4553614459, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r41736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24617283346 104485552128 :=
  path (face J) hinv route10r41736 (by decide +kernel)

/-- Row (2,10), `t = 41740 + 177147z`: buyer `24619642642 + 104485552128z`. -/
def route10r41740 : Chain :=
  ⟨⟨24619642642, 104485552128⟩, 16,
    [⟨⟨8645580955, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2277025435, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨9108101746, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r41740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24619642642 104485552128 :=
  path (face J) hinv route10r41740 (by decide +kernel)

/-- Row (2,10), `t = 41839 + 177147z`: buyer `24678035218 + 104485552128z`. -/
def route10r41839 : Chain :=
  ⟨⟨24678035218, 104485552128⟩, 16,
    [⟨⟨20822092210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18259408459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17332172884, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨19498694491, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r41839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24678035218 104485552128 :=
  path (face J) hinv route10r41839 (by decide +kernel)

/-- Row (2,10), `t = 41958 + 177147z`: buyer `24748224274 + 104485552128z`. -/
def route10r41958 : Chain :=
  ⟨⟨24748224274, 104485552128⟩, 16,
    [⟨⟨8690734450, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨9155670859, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r41958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24748224274 104485552128 :=
  path (face J) hinv route10r41958 (by decide +kernel)

/-- Row (2,10), `t = 42158 + 177147z`: buyer `24866189074 + 104485552128z`. -/
def route10r42158 : Chain :=
  ⟨⟨24866189074, 104485552128⟩, 16,
    [⟨⟨18398624500, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6899484331, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1724870962, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨5525819794, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r42158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24866189074 104485552128 :=
  path (face J) hinv route10r42158 (by decide +kernel)

/-- Row (2,10), `t = 42230 + 177147z`: buyer `24908656402 + 104485552128z`. -/
def route10r42230 : Chain :=
  ⟨⟨24908656402, 104485552128⟩, 16,
    [⟨⟨18430046299, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5535256978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r42230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24908656402 104485552128 :=
  path (face J) hinv route10r42230 (by decide +kernel)

/-- Row (2,10), `t = 42406 + 177147z`: buyer `25012465426 + 104485552128z`. -/
def route10r42406 : Chain :=
  ⟨⟨25012465426, 104485552128⟩, 16,
    [⟨⟨9253427572, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3903789970, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9253427563, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨19762935643, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r42406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25012465426 104485552128 :=
  path (face J) hinv route10r42406 (by decide +kernel)

/-- Row (2,10), `t = 42411 + 177147z`: buyer `25015414546 + 104485552128z`. -/
def route10r42411 : Chain :=
  ⟨⟨25015414546, 104485552128⟩, 16,
    [⟨⟨21106756018, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10411333426, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨15617000116, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨6940888939, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨18509037211, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r42411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25015414546 104485552128 :=
  path (face J) hinv route10r42411 (by decide +kernel)

/-- Row (2,10), `t = 42635 + 177147z`: buyer `25147535122 + 104485552128z`. -/
def route10r42635 : Chain :=
  ⟨⟨25147535122, 104485552128⟩, 16,
    [⟨⟨21218232754, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18606793915, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨698542642, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨13246438258, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨5588341138, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r42635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25147535122 104485552128 :=
  path (face J) hinv route10r42635 (by decide +kernel)

/-- Row (2,10), `t = 42684 + 177147z`: buyer `25176436498 + 104485552128z`. -/
def route10r42684 : Chain :=
  ⟨⟨25176436498, 104485552128⟩, 16,
    [⟨⟨14919369778, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨18628178203, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r42684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25176436498 104485552128 :=
  path (face J) hinv route10r42684 (by decide +kernel)

/-- Row (2,10), `t = 42774 + 177147z`: buyer `25229520658 + 104485552128z`. -/
def route10r42774 : Chain :=
  ⟨⟨25229520658, 104485552128⟩, 16,
    [⟨⟨21287408050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9333727723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21000887380, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨984416500, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨9333726706, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨437518450, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨4429874683, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r42774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25229520658 104485552128 :=
  path (face J) hinv route10r42774 (by decide +kernel)

/-- Row (2,10), `t = 42957 + 177147z`: buyer `25337458450 + 104485552128z`. -/
def route10r42957 : Chain :=
  ⟨⟨25337458450, 104485552128⟩, 16,
    [⟨⟨21378480562, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18747319186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18747319195, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r42957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25337458450 104485552128 :=
  path (face J) hinv route10r42957 (by decide +kernel)

/-- Row (2,10), `t = 42977 + 177147z`: buyer `25349254930 + 104485552128z`. -/
def route10r42977 : Chain :=
  ⟨⟨25349254930, 104485552128⟩, 16,
    [⟨⟨18756047476, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15825415348, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨586126450, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨5633167762, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r42977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25349254930 104485552128 :=
  path (face J) hinv route10r42977 (by decide +kernel)

/-- Row (2,10), `t = 43009 + 177147z`: buyer `25368129298 + 104485552128z`. -/
def route10r43009 : Chain :=
  ⟨⟨25368129298, 104485552128⟩, 16,
    [⟨⟨18770012722, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6681318004, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r43009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25368129298 104485552128 :=
  path (face J) hinv route10r43009 (by decide +kernel)

/-- Row (2,10), `t = 43158 + 177147z`: buyer `25456013074 + 104485552128z`. -/
def route10r43158 : Chain :=
  ⟨⟨25456013074, 104485552128⟩, 16,
    [⟨⟨21478511026, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7542522388, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨2514174130, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨2354379796, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18835038388, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r43158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25456013074 104485552128 :=
  path (face J) hinv route10r43158 (by decide +kernel)

/-- Row (2,10), `t = 43247 + 177147z`: buyer `25508507410 + 104485552128z`. -/
def route10r43247 : Chain :=
  ⟨⟨25508507410, 104485552128⟩, 16,
    [⟨⟨12106576756, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨18873879220, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6718289842, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨24910651, 102036672⟩, true, 6, 6⟩,
     ⟨⟨5668557202, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r43247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25508507410 104485552128 :=
  path (face J) hinv route10r43247 (by decide +kernel)

/-- Row (2,10), `t = 43276 + 177147z`: buyer `25525612306 + 104485552128z`. -/
def route10r43276 : Chain :=
  ⟨⟨25525612306, 104485552128⟩, 16,
    [⟨⟨5975817787, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨18886535227, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r43276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25525612306 104485552128 :=
  path (face J) hinv route10r43276 (by decide +kernel)

/-- Row (2,10), `t = 43526 + 177147z`: buyer `25673068306 + 104485552128z`. -/
def route10r43526 : Chain :=
  ⟨⟨25673068306, 104485552128⟩, 16,
    [⟨⟨18995638699, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5705126290, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r43526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25673068306 104485552128 :=
  path (face J) hinv route10r43526 (by decide +kernel)

/-- Row (2,10), `t = 43731 + 177147z`: buyer `25793982226 + 104485552128z`. -/
def route10r43731 : Chain :=
  ⟨⟨25793982226, 104485552128⟩, 16,
    [⟨⟨20380430395, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4025764027, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4771275634, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8051528242, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9542551771, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r43731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25793982226 104485552128 :=
  path (face J) hinv route10r43731 (by decide +kernel)

/-- Row (2,10), `t = 43776 + 177147z`: buyer `25820524306 + 104485552128z`. -/
def route10r43776 : Chain :=
  ⟨⟨25820524306, 104485552128⟩, 16,
    [⟨⟨21786067378, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3400233652, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨18134579476, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨19104742171, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r43776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25820524306 104485552128 :=
  path (face J) hinv route10r43776 (by decide +kernel)

/-- Row (2,10), `t = 43777 + 177147z`: buyer `25821114130 + 104485552128z`. -/
def route10r43777 : Chain :=
  ⟨⟨25821114130, 104485552128⟩, 16,
    [⟨⟨9552589291, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r43777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25821114130 104485552128 :=
  path (face J) hinv route10r43777 (by decide +kernel)

/-- Row (2,10), `t = 43977 + 177147z`: buyer `25939078930 + 104485552128z`. -/
def route10r43977 : Chain :=
  ⟨⟨25939078930, 104485552128⟩, 16,
    [⟨⟨6831691570, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨18217844299, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨2024204923, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨19192461364, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r43977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25939078930 104485552128 :=
  path (face J) hinv route10r43977 (by decide +kernel)

/-- Row (2,10), `t = 44093 + 177147z`: buyer `26007498514 + 104485552128z`. -/
def route10r44093 : Chain :=
  ⟨⟨26007498514, 104485552128⟩, 16,
    [⟨⟨21943826866, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4628775979, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨9621542683, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨722430514, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨451009810, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨5779444114, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r44093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26007498514 104485552128 :=
  path (face J) hinv route10r44093 (by decide +kernel)

/-- Row (2,10), `t = 44138 + 177147z`: buyer `26034040594 + 104485552128z`. -/
def route10r44138 : Chain :=
  ⟨⟨26034040594, 104485552128⟩, 16,
    [⟨⟨19262723995, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨723167794, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨10835282251, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5785342354, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r44138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26034040594 104485552128 :=
  path (face J) hinv route10r44138 (by decide +kernel)

/-- Row (2,10), `t = 44233 + 177147z`: buyer `26090073874 + 104485552128z`. -/
def route10r44233 : Chain :=
  ⟨⟨26090073874, 104485552128⟩, 16,
    [⟨⟨12382593652, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨19304183314, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨644199355, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨8143952338, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r44233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26090073874 104485552128 :=
  path (face J) hinv route10r44233 (by decide +kernel)

/-- Row (2,10), `t = 44250 + 177147z`: buyer `26100100882 + 104485552128z`. -/
def route10r44250 : Chain :=
  ⟨⟨26100100882, 104485552128⟩, 16,
    [⟨⟨15466726450, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨107407819, 429981696⟩, true, 16, 16⟩,
     ⟨⟨19311602356, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r44250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26100100882 104485552128 :=
  path (face J) hinv route10r44250 (by decide +kernel)

/-- Row (2,10), `t = 44282 + 177147z`: buyer `26118975250 + 104485552128z`. -/
def route10r44282 : Chain :=
  ⟨⟨26118975250, 104485552128⟩, 16,
    [⟨⟨19325567602, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨725527090, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨10318607506, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5804216722, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r44282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26118975250 104485552128 :=
  path (face J) hinv route10r44282 (by decide +kernel)

/-- Row (2,10), `t = 44315 + 177147z`: buyer `26138439442 + 104485552128z`. -/
def route10r44315 : Chain :=
  ⟨⟨26138439442, 104485552128⟩, 16,
    [⟨⟨23234168395, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨53782795, 214990848⟩, true, 15, 15⟩,
     ⟨⟨19339969195, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3872361394, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨13768396084, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r44315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26138439442 104485552128 :=
  path (face J) hinv route10r44315 (by decide +kernel)

/-- Row (2,10), `t = 44350 + 177147z`: buyer `26159083282 + 104485552128z`. -/
def route10r44350 : Chain :=
  ⟨⟨26159083282, 104485552128⟩, 16,
    [⟨⟨22071726514, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8165493451, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9186179860, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4838810932, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨20668905307, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r44350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26159083282 104485552128 :=
  path (face J) hinv route10r44350 (by decide +kernel)

/-- Row (2,10), `t = 44467 + 177147z`: buyer `26228092690 + 104485552128z`. -/
def route10r44467 : Chain :=
  ⟨⟨26228092690, 104485552128⟩, 16,
    [⟨⟨12448098676, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨9703152082, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6907810420, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r44467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26228092690 104485552128 :=
  path (face J) hinv route10r44467 (by decide +kernel)

/-- Row (2,10), `t = 44701 + 177147z`: buyer `26366111506 + 104485552128z`. -/
def route10r44701 : Chain :=
  ⟨⟨26366111506, 104485552128⟩, 16,
    [⟨⟨22246406578, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19508425012, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1028764603, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨5208121108, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨6172587604, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r44701_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26366111506 104485552128 :=
  path (face J) hinv route10r44701 (by decide +kernel)

/-- Row (2,10), `t = 44710 + 177147z`: buyer `26371419922 + 104485552128z`. -/
def route10r44710 : Chain :=
  ⟨⟨26371419922, 104485552128⟩, 16,
    [⟨⟨19512352747, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10418338738, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨6945559156, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r44710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26371419922 104485552128 :=
  path (face J) hinv route10r44710 (by decide +kernel)

/-- Row (2,10), `t = 44734 + 177147z`: buyer `26385575698 + 104485552128z`. -/
def route10r44734 : Chain :=
  ⟨⟨26385575698, 104485552128⟩, 16,
    [⟨⟨22262829490, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9761413330, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨24708577492, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨651495700, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨16472385010, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r44734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26385575698 104485552128 :=
  path (face J) hinv route10r44734 (by decide +kernel)

/-- Row (2,10), `t = 44768 + 177147z`: buyer `26405629714 + 104485552128z`. -/
def route10r44768 : Chain :=
  ⟨⟨26405629714, 104485552128⟩, 16,
    [⟨⟨22279750066, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4699634779, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨9768832372, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10989936532, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5867917714, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r44768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26405629714 104485552128 :=
  path (face J) hinv route10r44768 (by decide +kernel)

/-- Row (2,10), `t = 44868 + 177147z`: buyer `26464612114 + 104485552128z`. -/
def route10r44868 : Chain :=
  ⟨⟨26464612114, 104485552128⟩, 16,
    [⟨⟨18586942939, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7342989643, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9790653106, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12391295284, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨19581306139, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r44868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26464612114 104485552128 :=
  path (face J) hinv route10r44868 (by decide +kernel)

/-- Row (2,10), `t = 44921 + 177147z`: buyer `26495872786 + 104485552128z`. -/
def route10r44921 : Chain :=
  ⟨⟨26495872786, 104485552128⟩, 16,
    [⟨⟨22355892658, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9802218034, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9802218043, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11027495188, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5887971730, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r44921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26495872786 104485552128 :=
  path (face J) hinv route10r44921 (by decide +kernel)

/-- Row (2,10), `t = 45069 + 177147z`: buyer `26583166738 + 104485552128z`. -/
def route10r45069 : Chain :=
  ⟨⟨26583166738, 104485552128⟩, 16,
    [⟨⟨22429546930, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19669025323, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9834512500, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3687942196, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨19669025332, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r45069_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26583166738 104485552128 :=
  path (face J) hinv route10r45069 (by decide +kernel)

/-- Row (2,10), `t = 45101 + 177147z`: buyer `26602041106 + 104485552128z`. -/
def route10r45101 : Chain :=
  ⟨⟨26602041106, 104485552128⟩, 16,
    [⟨⟨4920747643, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22143364372, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨19682990578, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5911564690, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26602041106 104485552128 :=
  path (face J) hinv route10r45101 (by decide +kernel)

/-- Row (2,10), `t = 45141 + 177147z`: buyer `26625634066 + 104485552128z`. -/
def route10r45141 : Chain :=
  ⟨⟨26625634066, 104485552128⟩, 16,
    [⟨⟨19700447131, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r45141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26625634066 104485552128 :=
  path (face J) hinv route10r45141 (by decide +kernel)

/-- Row (2,10), `t = 45164 + 177147z`: buyer `26639200018 + 104485552128z`. -/
def route10r45164 : Chain :=
  ⟨⟨26639200018, 104485552128⟩, 16,
    [⟨⟨22476825010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11087147611, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨739977778, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨19710484651, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨5919822226, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26639200018 104485552128 :=
  path (face J) hinv route10r45164 (by decide +kernel)

/-- Row (2,10), `t = 45234 + 177147z`: buyer `26680487698 + 104485552128z`. -/
def route10r45234 : Chain :=
  ⟨⟨26680487698, 104485552128⟩, 16,
    [⟨⟨22511661490, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨1388041426, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨9870516811, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r45234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26680487698 104485552128 :=
  path (face J) hinv route10r45234 (by decide +kernel)

/-- Row (2,10), `t = 45342 + 177147z`: buyer `26744188690 + 104485552128z`. -/
def route10r45342 : Chain :=
  ⟨⟨26744188690, 104485552128⟩, 16,
    [⟨⟨22565409202, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨19788166315, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1236760507, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨19788166324, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r45342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26744188690 104485552128 :=
  path (face J) hinv route10r45342 (by decide +kernel)

/-- Row (2,10), `t = 45403 + 177147z`: buyer `26780167954 + 104485552128z`. -/
def route10r45403 : Chain :=
  ⟨⟨26780167954, 104485552128⟩, 16,
    [⟨⟨22595766706, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9907393780, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14861090674, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨21159638875, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r45403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26780167954 104485552128 :=
  path (face J) hinv route10r45403 (by decide +kernel)

/-- Row (2,10), `t = 45434 + 177147z`: buyer `26798452498 + 104485552128z`. -/
def route10r45434 : Chain :=
  ⟨⟨26798452498, 104485552128⟩, 16,
    [⟨⟨12718796788, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨19828316395, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10587042955, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨1176338107, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨5955211666, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26798452498 104485552128 :=
  path (face J) hinv route10r45434 (by decide +kernel)

/-- Row (2,10), `t = 45590 + 177147z`: buyer `26890465042 + 104485552128z`. -/
def route10r45590 : Chain :=
  ⟨⟨26890465042, 104485552128⟩, 16,
    [⟨⟨11191723291, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨174870676, 679477248⟩, true, 23, 23⟩,
     ⟨⟨9948198484, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r45590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26890465042 104485552128 :=
  path (face J) hinv route10r45590 (by decide +kernel)

/-- Row (2,10), `t = 45596 + 177147z`: buyer `26894003986 + 104485552128z`. -/
def route10r45596 : Chain :=
  ⟨⟨26894003986, 104485552128⟩, 16,
    [⟨⟨16789794283, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨747055666, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨9949507723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5976445330, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26894003986 104485552128 :=
  path (face J) hinv route10r45596 (by decide +kernel)

/-- Row (2,10), `t = 45687 + 177147z`: buyer `26947677970 + 104485552128z`. -/
def route10r45687 : Chain :=
  ⟨⟨26947677970, 104485552128⟩, 16,
    [⟨⟨19938729115, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r45687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26947677970 104485552128 :=
  path (face J) hinv route10r45687 (by decide +kernel)

/-- Row (2,10), `t = 45733 + 177147z`: buyer `26974809874 + 104485552128z`. -/
def route10r45733 : Chain :=
  ⟨⟨26974809874, 104485552128⟩, 16,
    [⟨⟨19958804155, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12630180754, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r45733_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26974809874 104485552128 :=
  path (face J) hinv route10r45733 (by decide +kernel)

/-- Row (2,10), `t = 45740 + 177147z`: buyer `26978938642 + 104485552128z`. -/
def route10r45740 : Chain :=
  ⟨⟨26978938642, 104485552128⟩, 16,
    [⟨⟨22763479474, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9980929522, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨749414962, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨10658346130, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5995319698, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26978938642 104485552128 :=
  path (face J) hinv route10r45740 (by decide +kernel)

/-- Row (2,10), `t = 45776 + 177147z`: buyer `27000172306 + 104485552128z`. -/
def route10r45776 : Chain :=
  ⟨⟨27000172306, 104485552128⟩, 16,
    [⟨⟨19977569947, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11237383099, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨6000038290, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27000172306 104485552128 :=
  path (face J) hinv route10r45776 (by decide +kernel)

/-- Row (2,10), `t = 45839 + 177147z`: buyer `27037331218 + 104485552128z`. -/
def route10r45839 : Chain :=
  ⟨⟨27037331218, 104485552128⟩, 16,
    [⟨⟨22812748210, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4812064075, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨20005064020, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20005069618, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3750949396, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨26403643, 102036672⟩, true, 6, 6⟩,
     ⟨⟨6008295826, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27037331218 104485552128 :=
  path (face J) hinv route10r45839 (by decide +kernel)

/-- Row (2,10), `t = 45974 + 177147z`: buyer `27116957458 + 104485552128z`. -/
def route10r45974 : Chain :=
  ⟨⟨27116957458, 104485552128⟩, 16,
    [⟨⟨22879932850, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20063979892, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨470249524, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨8464491442, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨6025990546, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r45974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27116957458 104485552128 :=
  path (face J) hinv route10r45974 (by decide +kernel)

/-- Row (2,10), `t = 46141 + 177147z`: buyer `27215458066 + 104485552128z`. -/
def route10r46141 : Chain :=
  ⟨⟨27215458066, 104485552128⟩, 16,
    [⟨⟨12916711540, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨7167857266, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20136861019, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r46141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27215458066 104485552128 :=
  path (face J) hinv route10r46141 (by decide +kernel)

/-- Row (2,10), `t = 46200 + 177147z`: buyer `27250257682 + 104485552128z`. -/
def route10r46200 : Chain :=
  ⟨⟨27250257682, 104485552128⟩, 16,
    [⟨⟨5670733906, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨10081304722, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨17012201716, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r46200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27250257682 104485552128 :=
  path (face J) hinv route10r46200 (by decide +kernel)

/-- Row (2,10), `t = 46222 + 177147z`: buyer `27263233810 + 104485552128z`. -/
def route10r46222 : Chain :=
  ⟨⟨27263233810, 104485552128⟩, 16,
    [⟨⟨12765226987, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨126218674, 483729408⟩, true, 13, 13⟩,
     ⟨⟨10086105259, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15129157906, 57982058496⟩, true, 31, 31⟩], 16⟩

theorem row10r46222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27263233810 104485552128 :=
  path (face J) hinv route10r46222 (by decide +kernel)

/-- Row (2,10), `t = 46233 + 177147z`: buyer `27269721874 + 104485552128z`. -/
def route10r46233 : Chain :=
  ⟨⟨27269721874, 104485552128⟩, 16,
    [⟨⟨20177011099, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r46233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27269721874 104485552128 :=
  path (face J) hinv route10r46233 (by decide +kernel)

/-- Row (2,10), `t = 46406 + 177147z`: buyer `27371761426 + 104485552128z`. -/
def route10r46406 : Chain :=
  ⟨⟨27371761426, 104485552128⟩, 16,
    [⟨⟨12990894580, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨10126255348, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1068003442, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨168961483, 644972544⟩, true, 15, 15⟩,
     ⟨⟨6082613650, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r46406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27371761426 104485552128 :=
  path (face J) hinv route10r46406 (by decide +kernel)

/-- Row (2,10), `t = 46523 + 177147z`: buyer `27440770834 + 104485552128z`. -/
def route10r46523 : Chain :=
  ⟨⟨27440770834, 104485552128⟩, 16,
    [⟨⟨20303571124, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨79310827, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1903459771, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6097949074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r46523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27440770834 104485552128 :=
  path (face J) hinv route10r46523 (by decide +kernel)

/-- Row (2,10), `t = 46654 + 177147z`: buyer `27518037778 + 104485552128z`. -/
def route10r46654 : Chain :=
  ⟨⟨27518037778, 104485552128⟩, 16,
    [⟨⟨23218344370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2545092667, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7247549044, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r46654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27518037778 104485552128 :=
  path (face J) hinv route10r46654 (by decide +kernel)

/-- Row (2,10), `t = 46934 + 177147z`: buyer `27683188498 + 104485552128z`. -/
def route10r46934 : Chain :=
  ⟨⟨27683188498, 104485552128⟩, 16,
    [⟨⟨24607278667, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨2880412948, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨20482937236, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r46934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27683188498 104485552128 :=
  path (face J) hinv route10r46934 (by decide +kernel)

/-- Row (2,10), `t = 46980 + 177147z`: buyer `27710320402 + 104485552128z`. -/
def route10r46980 : Chain :=
  ⟨⟨27710320402, 104485552128⟩, 16,
    [⟨⟨23380582834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20503012267, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6487281172, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5766472180, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3844314802, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨11532944404, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r46980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27710320402 104485552128 :=
  path (face J) hinv route10r46980 (by decide +kernel)

/-- Row (2,10), `t = 47009 + 177147z`: buyer `27727425298 + 104485552128z`. -/
def route10r47009 : Chain :=
  ⟨⟨27727425298, 104485552128⟩, 16,
    [⟨⟨23395015090, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5128917067, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2564458516, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨6161650066, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r47009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27727425298 104485552128 :=
  path (face J) hinv route10r47009 (by decide +kernel)

/-- Row (2,10), `t = 47044 + 177147z`: buyer `27748069138 + 104485552128z`. -/
def route10r47044 : Chain :=
  ⟨⟨27748069138, 104485552128⟩, 16,
    [⟨⟨10265471380, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8028955, 30233088⟩, false, 9, 9⟩,
     ⟨⟨7308133435, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r47044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27748069138 104485552128 :=
  path (face J) hinv route10r47044 (by decide +kernel)

/-- Row (2,10), `t = 47225 + 177147z`: buyer `27854827282 + 104485552128z`. -/
def route10r47225 : Chain :=
  ⟨⟨27854827282, 104485552128⟩, 16,
    [⟨⟨13220162164, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨10304966836, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3260555956, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨966090610, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6189961618, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r47225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27854827282 104485552128 :=
  path (face J) hinv route10r47225 (by decide +kernel)

/-- Row (2,10), `t = 47342 + 177147z`: buyer `27923836690 + 104485552128z`. -/
def route10r47342 : Chain :=
  ⟨⟨27923836690, 104485552128⟩, 16,
    [⟨⟨20660994100, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2451475378, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨7747872859, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨6205297042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r47342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27923836690 104485552128 :=
  path (face J) hinv route10r47342 (by decide +kernel)

/-- Row (2,10), `t = 47414 + 177147z`: buyer `27966304018 + 104485552128z`. -/
def route10r47414 : Chain :=
  ⟨⟨27966304018, 104485552128⟩, 16,
    [⟨⟨20692415899, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11639483947, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨6214734226, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r47414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27966304018 104485552128 :=
  path (face J) hinv route10r47414 (by decide +kernel)

/-- Row (2,10), `t = 47431 + 177147z`: buyer `27976331026 + 104485552128z`. -/
def route10r47431 : Chain :=
  ⟨⟨27976331026, 104485552128⟩, 16,
    [⟨⟨23605029298, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20699834932, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5174958763, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5526188884, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨5821828372, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨9824335723, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r47431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27976331026 104485552128 :=
  path (face J) hinv route10r47431 (by decide +kernel)

/-- Row (2,10), `t = 47707 + 177147z`: buyer `28139122450 + 104485552128z`. -/
def route10r47707 : Chain :=
  ⟨⟨28139122450, 104485552128⟩, 16,
    [⟨⟨23742384562, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20820285163, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨130273714, 483729408⟩, false, 13, 13⟩,
     ⟨⟨11116690354, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨20820285172, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r47707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28139122450 104485552128 :=
  path (face J) hinv route10r47707 (by decide +kernel)

/-- Row (2,10), `t = 47754 + 177147z`: buyer `28166844178 + 104485552128z`. -/
def route10r47754 : Chain :=
  ⟨⟨28166844178, 104485552128⟩, 16,
    [⟨⟨23765774770, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5210199154, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10420398379, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23445896203, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r47754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28166844178 104485552128 :=
  path (face J) hinv route10r47754 (by decide +kernel)

/-- Row (2,10), `t = 47774 + 177147z`: buyer `28178640658 + 104485552128z`. -/
def route10r47774 : Chain :=
  ⟨⟨28178640658, 104485552128⟩, 16,
    [⟨⟨11727857755, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨10424762452, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1465982164, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨6261920146, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r47774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28178640658 104485552128 :=
  path (face J) hinv route10r47774 (by decide +kernel)

/-- Row (2,10), `t = 47779 + 177147z`: buyer `28181589778 + 104485552128z`. -/
def route10r47779 : Chain :=
  ⟨⟨28181589778, 104485552128⟩, 16,
    [⟨⟨14844623419, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨20851706971, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r47779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28181589778 104485552128 :=
  path (face J) hinv route10r47779 (by decide +kernel)

/-- Row (2,10), `t = 47914 + 177147z`: buyer `28261216018 + 104485552128z`. -/
def route10r47914 : Chain :=
  ⟨⟨28261216018, 104485552128⟩, 16,
    [⟨⟨23845401010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4962188818, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨20910622834, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨22329849691, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r47914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28261216018 104485552128 :=
  path (face J) hinv route10r47914 (by decide +kernel)

/-- Row (2,10), `t = 48026 + 177147z`: buyer `28327276306 + 104485552128z`. -/
def route10r48026 : Chain :=
  ⟨⟨28327276306, 104485552128⟩, 16,
    [⟨⟨13444390900, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨20959501195, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨20959501204, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨982476658, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨3315858571, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨6294950290, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r48026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28327276306 104485552128 :=
  path (face J) hinv route10r48026 (by decide +kernel)

/-- Row (2,10), `t = 48105 + 177147z`: buyer `28373872402 + 104485552128z`. -/
def route10r48105 : Chain :=
  ⟨⟨28373872402, 104485552128⟩, 16,
    [⟨⟨23940454834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10496988946, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r48105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28373872402 104485552128 :=
  path (face J) hinv route10r48105 (by decide +kernel)

/-- Row (2,10), `t = 48233 + 177147z`: buyer `28449369874 + 104485552128z`. -/
def route10r48233 : Chain :=
  ⟨⟨28449369874, 104485552128⟩, 16,
    [⟨⟨21049838875, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨790260274, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨5920267186, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3330150292, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨6322082194, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r48233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28449369874 104485552128 :=
  path (face J) hinv route10r48233 (by decide +kernel)

/-- Row (2,10), `t = 48239 + 177147z`: buyer `28452908818 + 104485552128z`. -/
def route10r48239 : Chain :=
  ⟨⟨28452908818, 104485552128⟩, 16,
    [⟨⟨2631557170, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨21052457362, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r48239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28452908818 104485552128 :=
  path (face J) hinv route10r48239 (by decide +kernel)

/-- Row (2,10), `t = 48296 + 177147z`: buyer `28486528786 + 104485552128z`. -/
def route10r48296 : Chain :=
  ⟨⟨28486528786, 104485552128⟩, 16,
    [⟨⟨13519973620, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨21077332948, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5927999860, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨5927999851, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6330339730, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r48296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28486528786 104485552128 :=
  path (face J) hinv route10r48296 (by decide +kernel)

/-- Row (2,10), `t = 48421 + 177147z`: buyer `28560256786 + 104485552128z`. -/
def route10r48421 : Chain :=
  ⟨⟨28560256786, 104485552128⟩, 16,
    [⟨⟨24097716658, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7924456756, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨10565942347, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11886685138, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r48421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28560256786 104485552128 :=
  path (face J) hinv route10r48421 (by decide +kernel)

/-- Row (2,10), `t = 48422 + 177147z`: buyer `28560846610 + 104485552128z`. -/
def route10r48422 : Chain :=
  ⟨⟨28560846610, 104485552128⟩, 16,
    [⟨⟨24098214322, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23773861234, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5283080308, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨557199883, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨104474971, 382205952⟩, true, 19, 19⟩,
     ⟨⟨6346854802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r48422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28560846610 104485552128 :=
  path (face J) hinv route10r48422 (by decide +kernel)

/-- Row (2,10), `t = 48526 + 177147z`: buyer `28622188306 + 104485552128z`. -/
def route10r48526 : Chain :=
  ⟨⟨28622188306, 104485552128⟩, 16,
    [⟨⟨24149971378, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17868691243, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8480648404, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨21177708148, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r48526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28622188306 104485552128 :=
  path (face J) hinv route10r48526 (by decide +kernel)

/-- Row (2,10), `t = 48654 + 177147z`: buyer `28697685778 + 104485552128z`. -/
def route10r48654 : Chain :=
  ⟨⟨28697685778, 104485552128⟩, 16,
    [⟨⟨20155301947, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨139967371, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1492985332, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨10616784562, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r48654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28697685778 104485552128 :=
  path (face J) hinv route10r48654 (by decide +kernel)

/-- Row (2,10), `t = 48894 + 177147z`: buyer `28839243538 + 104485552128z`. -/
def route10r48894 : Chain :=
  ⟨⟨28839243538, 104485552128⟩, 16,
    [⟨⟨3797760466, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨21338308459, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r48894_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28839243538 104485552128 :=
  path (face J) hinv route10r48894 (by decide +kernel)

/-- Row (2,10), `t = 49019 + 177147z`: buyer `28912971538 + 104485552128z`. -/
def route10r49019 : Chain :=
  ⟨⟨28912971538, 104485552128⟩, 16,
    [⟨⟨24395319730, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15229878004, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5348214964, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10696430098, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r49019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28912971538 104485552128 :=
  path (face J) hinv route10r49019 (by decide +kernel)

/-- Row (2,10), `t = 49072 + 177147z`: buyer `28944232210 + 104485552128z`. -/
def route10r49072 : Chain :=
  ⟨⟨28944232210, 104485552128⟩, 16,
    [⟨⟨15246344539, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5353997428, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨21415990132, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r49072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28944232210 104485552128 :=
  path (face J) hinv route10r49072 (by decide +kernel)

/-- Row (2,10), `t = 49295 + 177147z`: buyer `29075762962 + 104485552128z`. -/
def route10r49295 : Chain :=
  ⟨⟨29075762962, 104485552128⟩, 16,
    [⟨⟨2689163803, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨16134982795, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨21513310228, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10210418731, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨6461280658, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r49295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29075762962 104485552128 :=
  path (face J) hinv route10r49295 (by decide +kernel)

/-- Row (2,10), `t = 49409 + 177147z`: buyer `29143002898 + 104485552128z`. -/
def route10r49409 : Chain :=
  ⟨⟨29143002898, 104485552128⟩, 16,
    [⟨⟨25904891467, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨1347691339, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨89947540, 322486272⟩, false, 14, 14⟩,
     ⟨⟨16172296210, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r49409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29143002898 104485552128 :=
  path (face J) hinv route10r49409 (by decide +kernel)

/-- Row (2,10), `t = 49412 + 177147z`: buyer `29144772370 + 104485552128z`. -/
def route10r49412 : Chain :=
  ⟨⟨29144772370, 104485552128⟩, 16,
    [⟨⟨10782185428, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3411550891, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1010829844, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6476616082, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r49412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29144772370 104485552128 :=
  path (face J) hinv route10r49412 (by decide +kernel)

/-- Row (2,10), `t = 49644 + 177147z`: buyer `29281611538 + 104485552128z`. -/
def route10r49644 : Chain :=
  ⟨⟨29281611538, 104485552128⟩, 16,
    [⟨⟨23136088123, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨5141352916, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨21665618875, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r49644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29281611538 104485552128 :=
  path (face J) hinv route10r49644 (by decide +kernel)

/-- Row (2,10), `t = 49690 + 177147z`: buyer `29308743442 + 104485552128z`. -/
def route10r49690 : Chain :=
  ⟨⟨29308743442, 104485552128⟩, 16,
    [⟨⟨24396405652, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨285895378, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨18297304210, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨21685693915, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r49690_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29308743442 104485552128 :=
  path (face J) hinv route10r49690 (by decide +kernel)

/-- Row (2,10), `t = 49721 + 177147z`: buyer `29327027986 + 104485552128z`. -/
def route10r49721 : Chain :=
  ⟨⟨29327027986, 104485552128⟩, 16,
    [⟨⟨24744679858, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20597309083, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨5424805684, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨127143883, 452984832⟩, false, 24, 24⟩,
     ⟨⟨8137208530, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r49721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29327027986 104485552128 :=
  path (face J) hinv route10r49721 (by decide +kernel)

/-- Row (2,10), `t = 49752 + 177147z`: buyer `29345312530 + 104485552128z`. -/
def route10r49752 : Chain :=
  ⟨⟨29345312530, 104485552128⟩, 16,
    [⟨⟨24760107442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24426845515, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨28657531, 102036672⟩, false, 6, 6⟩,
     ⟨⟨2035570411, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨2714093947, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r49752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29345312530 104485552128 :=
  path (face J) hinv route10r49752 (by decide +kernel)

/-- Row (2,10), `t = 49831 + 177147z`: buyer `29391908626 + 104485552128z`. -/
def route10r49831 : Chain :=
  ⟨⟨29391908626, 104485552128⟩, 16,
    [⟨⟨10321438420, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨21747228274, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r49831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29391908626 104485552128 :=
  path (face J) hinv route10r49831 (by decide +kernel)

/-- Row (2,10), `t = 50118 + 177147z`: buyer `29561188114 + 104485552128z`. -/
def route10r50118 : Chain :=
  ⟨⟨29561188114, 104485552128⟩, 16,
    [⟨⟨5839247035, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨5468119732, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1025272468, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨21872479060, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r50118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29561188114 104485552128 :=
  path (face J) hinv route10r50118 (by decide +kernel)

/-- Row (2,10), `t = 50164 + 177147z`: buyer `29588320018 + 104485552128z`. -/
def route10r50164 : Chain :=
  ⟨⟨29588320018, 104485552128⟩, 16,
    [⟨⟨6926940946, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨243525268, 859963392⟩, true, 17, 17⟩,
     ⟨⟨21892554100, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r50164_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29588320018 104485552128 :=
  path (face J) hinv route10r50164 (by decide +kernel)

/-- Row (2,10), `t = 50259 + 177147z`: buyer `29644353298 + 104485552128z`. -/
def route10r50259 : Chain :=
  ⟨⟨29644353298, 104485552128⟩, 16,
    [⟨⟨11711349451, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21934013419, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r50259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29644353298 104485552128 :=
  path (face J) hinv route10r50259 (by decide +kernel)

/-- Row (2,10), `t = 50289 + 177147z`: buyer `29662048018 + 104485552128z`. -/
def route10r50289 : Chain :=
  ⟨⟨29662048018, 104485552128⟩, 16,
    [⟨⟨25027353010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10973552914, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r50289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29662048018 104485552128 :=
  path (face J) hinv route10r50289 (by decide +kernel)

/-- Row (2,10), `t = 50292 + 177147z`: buyer `29663817490 + 104485552128z`. -/
def route10r50292 : Chain :=
  ⟨⟨29663817490, 104485552128⟩, 16,
    [⟨⟨23438078011, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨4629743803, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨10974207115, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1953173170, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨10974207538, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r50292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29663817490 104485552128 :=
  path (face J) hinv route10r50292 (by decide +kernel)

/-- Row (2,10), `t = 50299 + 177147z`: buyer `29667946258 + 104485552128z`. -/
def route10r50299 : Chain :=
  ⟨⟨29667946258, 104485552128⟩, 16,
    [⟨⟨25032329650, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21951469963, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨325574164, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨11720670130, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨7813780084, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r50299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29667946258 104485552128 :=
  path (face J) hinv route10r50299 (by decide +kernel)

/-- Row (2,10), `t = 50391 + 177147z`: buyer `29722210066 + 104485552128z`. -/
def route10r50391 : Chain :=
  ⟨⟨29722210066, 104485552128⟩, 16,
    [⟨⟨7828071787, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨16493714290, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨6185143243, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨21991620052, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r50391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29722210066 104485552128 :=
  path (face J) hinv route10r50391 (by decide +kernel)

/-- Row (2,10), `t = 50645 + 177147z`: buyer `29872025362 + 104485552128z`. -/
def route10r50645 : Chain :=
  ⟨⟨29872025362, 104485552128⟩, 16,
    [⟨⟨11051234587, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨829778482, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨2950323499, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨11801294002, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨6638227858, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r50645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29872025362 104485552128 :=
  path (face J) hinv route10r50645 (by decide +kernel)

/-- Row (2,10), `t = 50654 + 177147z`: buyer `29877333778 + 104485552128z`. -/
def route10r50654 : Chain :=
  ⟨⟨29877333778, 104485552128⟩, 16,
    [⟨⟨25209000370, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2763299611, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨4426271668, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨15737854834, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨6639407506, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r50654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29877333778 104485552128 :=
  path (face J) hinv route10r50654 (by decide +kernel)

/-- Row (2,10), `t = 50668 + 177147z`: buyer `29885591314 + 104485552128z`. -/
def route10r50668 : Chain :=
  ⟨⟨29885591314, 104485552128⟩, 16,
    [⟨⟨5528126674, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨553436875, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨6641242507, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨13993070635, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨23613306715, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r50668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29885591314 104485552128 :=
  path (face J) hinv route10r50668 (by decide +kernel)

/-- Row (2,10), `t = 50699 + 177147z`: buyer `29903875858 + 104485552128z`. -/
def route10r50699 : Chain :=
  ⟨⟨29903875858, 104485552128⟩, 16,
    [⟨⟨3111473746, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11063017819, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2333605330, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨6645305746, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r50699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29903875858 104485552128 :=
  path (face J) hinv route10r50699 (by decide +kernel)

/-- Row (2,10), `t = 51012 + 177147z`: buyer `30088490770 + 104485552128z`. -/
def route10r51012 : Chain :=
  ⟨⟨30088490770, 104485552128⟩, 16,
    [⟨⟨25387164082, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5565658267, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3130682644, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨18784096660, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r51012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30088490770 104485552128 :=
  path (face J) hinv route10r51012 (by decide +kernel)

/-- Row (2,10), `t = 51055 + 177147z`: buyer `30113853202 + 104485552128z`. -/
def route10r51055 : Chain :=
  ⟨⟨30113853202, 104485552128⟩, 16,
    [⟨⟨22281398875, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r51055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30113853202 104485552128 :=
  path (face J) hinv route10r51055 (by decide +kernel)

/-- Row (2,10), `t = 51208 + 177147z`: buyer `30204096274 + 104485552128z`. -/
def route10r51208 : Chain :=
  ⟨⟨30204096274, 104485552128⟩, 16,
    [⟨⟨14335147252, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨11932482475, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5587042546, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11174084884, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25141691476, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r51208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30204096274 104485552128 :=
  path (face J) hinv route10r51208 (by decide +kernel)

/-- Row (2,10), `t = 51210 + 177147z`: buyer `30205275922 + 104485552128z`. -/
def route10r51210 : Chain :=
  ⟨⟨30205275922, 104485552128⟩, 16,
    [⟨⟨25485701554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22349043019, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r51210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30205275922 104485552128 :=
  path (face J) hinv route10r51210 (by decide +kernel)

/-- Row (2,10), `t = 51231 + 177147z`: buyer `30217662226 + 104485552128z`. -/
def route10r51231 : Chain :=
  ⟨⟨30217662226, 104485552128⟩, 16,
    [⟨⟨11937841867, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨9432368884, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨11179103860, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r51231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30217662226 104485552128 :=
  path (face J) hinv route10r51231 (by decide +kernel)

/-- Row (2,10), `t = 51239 + 177147z`: buyer `30222380818 + 104485552128z`. -/
def route10r51239 : Chain :=
  ⟨⟨30222380818, 104485552128⟩, 16,
    [⟨⟨25156911412, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨11180849554, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11180849419, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6716084626, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r51239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30222380818 104485552128 :=
  path (face J) hinv route10r51239 (by decide +kernel)

/-- Row (2,10), `t = 51302 + 177147z`: buyer `30259539730 + 104485552128z`. -/
def route10r51302 : Chain :=
  ⟨⟨30259539730, 104485552128⟩, 16,
    [⟨⟨22389193108, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨442755028, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨29550331, 102036672⟩, true, 6, 6⟩,
     ⟨⟨6724342162, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r51302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30259539730 104485552128 :=
  path (face J) hinv route10r51302 (by decide +kernel)

/-- Row (2,10), `t = 51320 + 177147z`: buyer `30270156562 + 104485552128z`. -/
def route10r51320 : Chain :=
  ⟨⟨30270156562, 104485552128⟩, 16,
    [⟨⟨11198524276, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11198523700, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨12598339339, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨6726701458, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r51320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30270156562 104485552128 :=
  path (face J) hinv route10r51320 (by decide +kernel)

/-- Row (2,10), `t = 51381 + 177147z`: buyer `30306135826 + 104485552128z`. -/
def route10r51381 : Chain :=
  ⟨⟨30306135826, 104485552128⟩, 16,
    [⟨⟨25570802098, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11211834898, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14189978548, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r51381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30306135826 104485552128 :=
  path (face J) hinv route10r51381 (by decide +kernel)

/-- Row (2,10), `t = 51483 + 177147z`: buyer `30366297874 + 104485552128z`. -/
def route10r51483 : Chain :=
  ⟨⟨30366297874, 104485552128⟩, 16,
    [⟨⟨28436295403, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨24684283, 84934656⟩, true, 20, 20⟩,
     ⟨⟨22468184020, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r51483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30366297874 104485552128 :=
  path (face J) hinv route10r51483 (by decide +kernel)

/-- Row (2,10), `t = 51601 + 177147z`: buyer `30435897106 + 104485552128z`. -/
def route10r51601 : Chain :=
  ⟨⟨30435897106, 104485552128⟩, 16,
    [⟨⟨22519680859, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r51601_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30435897106 104485552128 :=
  path (face J) hinv route10r51601 (by decide +kernel)

/-- Row (2,10), `t = 51648 + 177147z`: buyer `30463618834 + 104485552128z`. -/
def route10r51648 : Chain :=
  ⟨⟨30463618834, 104485552128⟩, 16,
    [⟨⟨25703678386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨9509143627, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨12678858226, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨11270096155, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r51648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30463618834 104485552128 :=
  path (face J) hinv route10r51648 (by decide +kernel)

/-- Row (2,10), `t = 51707 + 177147z`: buyer `30498418450 + 104485552128z`. -/
def route10r51707 : Chain :=
  ⟨⟨30498418450, 104485552128⟩, 16,
    [⟨⟨25733040562, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22565940724, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16065010603, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨753047371, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨1586667691, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨6777426322, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r51707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30498418450 104485552128 :=
  path (face J) hinv route10r51707 (by decide +kernel)

/-- Row (2,10), `t = 51756 + 177147z`: buyer `30527319826 + 104485552128z`. -/
def route10r51756 : Chain :=
  ⟨⟨30527319826, 104485552128⟩, 16,
    [⟨⟨18090263602, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨148891051, 509607936⟩, false, 21, 21⟩,
     ⟨⟨2680039099, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨22587325012, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r51756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30527319826 104485552128 :=
  path (face J) hinv route10r51756 (by decide +kernel)

/-- Row (2,10), `t = 51788 + 177147z`: buyer `30546194194 + 104485552128z`. -/
def route10r51788 : Chain :=
  ⟨⟨30546194194, 104485552128⟩, 16,
    [⟨⟨22601290258, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8475483826, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨22601290132, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨264858859, 905969664⟩, true, 25, 25⟩,
     ⟨⟨6788043154, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r51788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30546194194 104485552128 :=
  path (face J) hinv route10r51788 (by decide +kernel)

/-- Row (2,10), `t = 51828 + 177147z`: buyer `30569787154 + 104485552128z`. -/
def route10r51828 : Chain :=
  ⟨⟨30569787154, 104485552128⟩, 16,
    [⟨⟨24153905899, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨5654686699, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨94351195, 322486272⟩, true, 14, 14⟩,
     ⟨⟨22618746811, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r51828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30569787154 104485552128 :=
  path (face J) hinv route10r51828 (by decide +kernel)

/-- Row (2,10), `t = 51878 + 177147z`: buyer `30599278354 + 104485552128z`. -/
def route10r51878 : Chain :=
  ⟨⟨30599278354, 104485552128⟩, 16,
    [⟨⟨11320283755, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22640567698, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2014767316, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨6799839634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r51878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30599278354 104485552128 :=
  path (face J) hinv route10r51878 (by decide +kernel)

/-- Row (2,10), `t = 51921 + 177147z`: buyer `30624640786 + 104485552128z`. -/
def route10r51921 : Chain :=
  ⟨⟨30624640786, 104485552128⟩, 16,
    [⟨⟨28678218715, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨896194315, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨11329666651, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r51921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30624640786 104485552128 :=
  path (face J) hinv route10r51921 (by decide +kernel)

/-- Row (2,10), `t = 51967 + 177147z`: buyer `30651772690 + 104485552128z`. -/
def route10r51967 : Chain :=
  ⟨⟨30651772690, 104485552128⟩, 16,
    [⟨⟨25514334388, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨708731506, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2690964955, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨11339704171, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r51967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30651772690 104485552128 :=
  path (face J) hinv route10r51967 (by decide +kernel)

/-- Row (2,10), `t = 51986 + 177147z`: buyer `30662979346 + 104485552128z`. -/
def route10r51986 : Chain :=
  ⟨⟨30662979346, 104485552128⟩, 16,
    [⟨⟨22687700203, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6813995410, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r51986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30662979346 104485552128 :=
  path (face J) hinv route10r51986 (by decide +kernel)

/-- Row (2,10), `t = 52015 + 177147z`: buyer `30680084242 + 104485552128z`. -/
def route10r52015 : Chain :=
  ⟨⟨30680084242, 104485552128⟩, 16,
    [⟨⟨10773801874, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨22700356210, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r52015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30680084242 104485552128 :=
  path (face J) hinv route10r52015 (by decide +kernel)

/-- Row (2,10), `t = 52050 + 177147z`: buyer `30700728082 + 104485552128z`. -/
def route10r52050 : Chain :=
  ⟨⟨30700728082, 104485552128⟩, 16,
    [⟨⟨25903739314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10781051284, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨2129590450, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨532397611, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨11357815348, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r52050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30700728082 104485552128 :=
  path (face J) hinv route10r52050 (by decide +kernel)

/-- Row (2,10), `t = 52101 + 177147z`: buyer `30730809106 + 104485552128z`. -/
def route10r52101 : Chain :=
  ⟨⟨30730809106, 104485552128⟩, 16,
    [⟨⟨25929120178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨22737887794, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5684471947, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨22737887803, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r52101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30730809106 104485552128 :=
  path (face J) hinv route10r52101 (by decide +kernel)

/-- Row (2,10), `t = 52147 + 177147z`: buyer `30757941010 + 104485552128z`. -/
def route10r52147 : Chain :=
  ⟨⟨30757941010, 104485552128⟩, 16,
    [⟨⟨22757962843, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨8100856891, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r52147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30757941010 104485552128 :=
  path (face J) hinv route10r52147 (by decide +kernel)

/-- Row (2,10), `t = 52167 + 177147z`: buyer `30769737490 + 104485552128z`. -/
def route10r52167 : Chain :=
  ⟨⟨30769737490, 104485552128⟩, 16,
    [⟨⟨22766691124, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1200587275, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨10805285044, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r52167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30769737490 104485552128 :=
  path (face J) hinv route10r52167 (by decide +kernel)

/-- Row (2,10), `t = 52283 + 177147z`: buyer `30838157074 + 104485552128z`. -/
def route10r52283 : Chain :=
  ⟨⟨30838157074, 104485552128⟩, 16,
    [⟨⟨11408657563, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨21658623346, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6852923794, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r52283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30838157074 104485552128 :=
  path (face J) hinv route10r52283 (by decide +kernel)

/-- Row (2,10), `t = 52323 + 177147z`: buyer `30861750034 + 104485552128z`. -/
def route10r52323 : Chain :=
  ⟨⟨30861750034, 104485552128⟩, 16,
    [⟨⟨18288444466, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨178396651, 603979776⟩, false, 26, 26⟩,
     ⟨⟨8563039435, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨11417385844, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r52323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30861750034 104485552128 :=
  path (face J) hinv route10r52323 (by decide +kernel)

/-- Row (2,10), `t = 52380 + 177147z`: buyer `30895370002 + 104485552128z`. -/
def route10r52380 : Chain :=
  ⟨⟨30895370002, 104485552128⟩, 16,
    [⟨⟨16274104363, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨14465870443, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨2410978420, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨5714911819, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r52380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30895370002 104485552128 :=
  path (face J) hinv route10r52380 (by decide +kernel)

/-- Row (2,10), `t = 52391 + 177147z`: buyer `30901858066 + 104485552128z`. -/
def route10r52391 : Chain :=
  ⟨⟨30901858066, 104485552128⟩, 16,
    [⟨⟨22864447828, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5716111915, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9156106027, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨6867079570, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r52391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30901858066 104485552128 :=
  path (face J) hinv route10r52391 (by decide +kernel)

/-- Row (2,10), `t = 52607 + 177147z`: buyer `31029260050 + 104485552128z`. -/
def route10r52607 : Chain :=
  ⟨⟨31029260050, 104485552128⟩, 16,
    [⟨⟨22958713234, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3632140180, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨6895391122, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r52607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31029260050 104485552128 :=
  path (face J) hinv route10r52607 (by decide +kernel)

/-- Row (2,10), `t = 52820 + 177147z`: buyer `31154892562 + 104485552128z`. -/
def route10r52820 : Chain :=
  ⟨⟨31154892562, 104485552128⟩, 16,
    [⟨⟨27693237835, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨1080546994, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨11525834674, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4615539634, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨16410807604, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r52820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31154892562 104485552128 :=
  path (face J) hinv route10r52820 (by decide +kernel)

/-- Row (2,10), `t = 52920 + 177147z`: buyer `31213874962 + 104485552128z`. -/
def route10r52920 : Chain :=
  ⟨⟨31213874962, 104485552128⟩, 16,
    [⟨⟨26336706994, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12991112308, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨23095310770, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨23095310779, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r52920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31213874962 104485552128 :=
  path (face J) hinv route10r52920 (by decide +kernel)

/-- Row (2,10), `t = 52940 + 177147z`: buyer `31225671442 + 104485552128z`. -/
def route10r52940 : Chain :=
  ⟨⟨31225671442, 104485552128⟩, 16,
    [⟨⟨23104039051, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1827565588, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨12996021970, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r52940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31225671442 104485552128 :=
  path (face J) hinv route10r52940 (by decide +kernel)

/-- Row (2,10), `t = 53059 + 177147z`: buyer `31295860498 + 104485552128z`. -/
def route10r53059 : Chain :=
  ⟨⟨31295860498, 104485552128⟩, 16,
    [⟨⟨9768925819, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨11577986155, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r53059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31295860498 104485552128 :=
  path (face J) hinv route10r53059 (by decide +kernel)

/-- Row (2,10), `t = 53092 + 177147z`: buyer `31315324690 + 104485552128z`. -/
def route10r53092 : Chain :=
  ⟨⟨31315324690, 104485552128⟩, 16,
    [⟨⟨26422305202, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26066670706, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨14662502164, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨543055636, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨5792593492, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r53092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31315324690 104485552128 :=
  path (face J) hinv route10r53092 (by decide +kernel)

/-- Row (2,10), `t = 53167 + 177147z`: buyer `31359561490 + 104485552128z`. -/
def route10r53167 : Chain :=
  ⟨⟨31359561490, 104485552128⟩, 16,
    [⟨⟨8701164379, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨258103387, 859963392⟩, true, 17, 17⟩,
     ⟨⟨23203105012, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r53167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31359561490 104485552128 :=
  path (face J) hinv route10r53167 (by decide +kernel)

/-- Row (2,10), `t = 53286 + 177147z`: buyer `31429750546 + 104485552128z`. -/
def route10r53286 : Chain :=
  ⟨⟨31429750546, 104485552128⟩, 16,
    [⟨⟨11627519131, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r53286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31429750546 104485552128 :=
  path (face J) hinv route10r53286 (by decide +kernel)

/-- Row (2,10), `t = 53295 + 177147z`: buyer `31435058962 + 104485552128z`. -/
def route10r53295 : Chain :=
  ⟨⟨31435058962, 104485552128⟩, 16,
    [⟨⟨18628183090, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨726842674, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4657045780, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨11629482994, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r53295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31435058962 104485552128 :=
  path (face J) hinv route10r53295 (by decide +kernel)

/-- Row (2,10), `t = 53354 + 177147z`: buyer `31469858578 + 104485552128z`. -/
def route10r53354 : Chain :=
  ⟨⟨31469858578, 104485552128⟩, 16,
    [⟨⟨26552693170, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2910589300, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2910589426, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3683714482, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨6993301906, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r53354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31469858578 104485552128 :=
  path (face J) hinv route10r53354 (by decide +kernel)

/-- Row (2,10), `t = 53417 + 177147z`: buyer `31507017490 + 104485552128z`. -/
def route10r53417 : Chain :=
  ⟨⟨31507017490, 104485552128⟩, 16,
    [⟨⟨26584046002, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23312208475, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨14752256914, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨5532096340, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨57626002, 191102976⟩, false, 18, 18⟩,
     ⟨⟨7001559442, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r53417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31507017490 104485552128 :=
  path (face J) hinv route10r53417 (by decide +kernel)

/-- Row (2,10), `t = 53440 + 177147z`: buyer `31520583442 + 104485552128z`. -/
def route10r53440 : Chain :=
  ⟨⟨31520583442, 104485552128⟩, 16,
    [⟨⟨14959964404, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨9839072530, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8745842251, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨23322246004, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r53440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31520583442 104485552128 :=
  path (face J) hinv route10r53440 (by decide +kernel)

/-- Row (2,10), `t = 53466 + 177147z`: buyer `31535918866 + 104485552128z`. -/
def route10r53466 : Chain :=
  ⟨⟨31535918866, 104485552128⟩, 16,
    [⟨⟨26608431538, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3691447291, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨23333592763, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r53466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31535918866 104485552128 :=
  path (face J) hinv route10r53466 (by decide +kernel)

/-- Row (2,10), `t = 53559 + 177147z`: buyer `31590772498 + 104485552128z`. -/
def route10r53559 : Chain :=
  ⟨⟨31590772498, 104485552128⟩, 16,
    [⟨⟨26654714290, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7395736402, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6573987892, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨11687089627, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r53559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31590772498 104485552128 :=
  path (face J) hinv route10r53559 (by decide +kernel)

/-- Row (2,10), `t = 53579 + 177147z`: buyer `31602568978 + 104485552128z`. -/
def route10r53579 : Chain :=
  ⟨⟨31602568978, 104485552128⟩, 16,
    [⟨⟨14998875508, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨29593992340, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨730715860, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨23382908875, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨26305770034, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨7022793106, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r53579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31602568978 104485552128 :=
  path (face J) hinv route10r53579 (by decide +kernel)

/-- Row (2,10), `t = 53682 + 177147z`: buyer `31663320850 + 104485552128z`. -/
def route10r53682 : Chain :=
  ⟨⟨31663320850, 104485552128⟩, 16,
    [⟨⟨6254483131, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨463295035, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨11713929076, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨29650882987, 97844723712⟩, true, 27, 27⟩], 16⟩

theorem row10r53682_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31663320850 104485552128 :=
  path (face J) hinv route10r53682 (by decide +kernel)

/-- Row (2,10), `t = 53694 + 177147z`: buyer `31670398738 + 104485552128z`. -/
def route10r53694 : Chain :=
  ⟨⟨31670398738, 104485552128⟩, 16,
    [⟨⟨25023524923, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨11716547563, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r53694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31670398738 104485552128 :=
  path (face J) hinv route10r53694 (by decide +kernel)

/-- Row (2,10), `t = 53740 + 177147z`: buyer `31697530642 + 104485552128z`. -/
def route10r53740 : Chain :=
  ⟨⟨31697530642, 104485552128⟩, 16,
    [⟨⟨11726585083, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r53740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31697530642 104485552128 :=
  path (face J) hinv route10r53740 (by decide +kernel)

/-- Row (2,10), `t = 53782 + 177147z`: buyer `31722303250 + 104485552128z`. -/
def route10r53782 : Chain :=
  ⟨⟨31722303250, 104485552128⟩, 16,
    [⟨⟨15055702516, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨23471499547, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3133066987, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨6601359250, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨19804077748, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r53782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31722303250 104485552128 :=
  path (face J) hinv route10r53782 (by decide +kernel)

/-- Row (2,10), `t = 53822 + 177147z`: buyer `31745896210 + 104485552128z`. -/
def route10r53822 : Chain :=
  ⟨⟨31745896210, 104485552128⟩, 16,
    [⟨⟨5872239028, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1393509835, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨7054643602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r53822_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31745896210 104485552128 :=
  path (face J) hinv route10r53822 (by decide +kernel)

/-- Row (2,10), `t = 54029 + 177147z`: buyer `31867989778 + 104485552128z`. -/
def route10r54029 : Chain :=
  ⟨⟨31867989778, 104485552128⟩, 16,
    [⟨⟨23579293780, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29842543963, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨7081775506, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r54029_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31867989778 104485552128 :=
  path (face J) hinv route10r54029 (by decide +kernel)

/-- Row (2,10), `t = 54334 + 177147z`: buyer `32047886098 + 104485552128z`. -/
def route10r54334 : Chain :=
  ⟨⟨32047886098, 104485552128⟩, 16,
    [⟨⟨2964050002, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13338225010, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8440595515, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r54334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32047886098 104485552128 :=
  path (face J) hinv route10r54334 (by decide +kernel)

/-- Row (2,10), `t = 54558 + 177147z`: buyer `32180006674 + 104485552128z`. -/
def route10r54558 : Chain :=
  ⟨⟨32180006674, 104485552128⟩, 16,
    [⟨⟨27151880626, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23810156722, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2511227467, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨23810156731, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r54558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32180006674 104485552128 :=
  path (face J) hinv route10r54558 (by decide +kernel)

/-- Row (2,10), `t = 54578 + 177147z`: buyer `32191803154 + 104485552128z`. -/
def route10r54578 : Chain :=
  ⟨⟨32191803154, 104485552128⟩, 16,
    [⟨⟨23818885003, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3768222043, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨7153734034, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r54578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32191803154 104485552128 :=
  path (face J) hinv route10r54578 (by decide +kernel)

/-- Row (2,10), `t = 54749 + 177147z`: buyer `32292663058 + 104485552128z`. -/
def route10r54749 : Chain :=
  ⟨⟨32292663058, 104485552128⟩, 16,
    [⟨⟨11946755890, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2520018802, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨7176147346, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r54749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32292663058 104485552128 :=
  path (face J) hinv route10r54749 (by decide +kernel)

/-- Row (2,10), `t = 54825 + 177147z`: buyer `32337489682 + 104485552128z`. -/
def route10r54825 : Chain :=
  ⟨⟨32337489682, 104485552128⟩, 16,
    [⟨⟨25550609131, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨9581478418, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨23926679218, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3364689268, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r54825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32337489682 104485552128 :=
  path (face J) hinv route10r54825 (by decide +kernel)

/-- Row (2,10), `t = 54924 + 177147z`: buyer `32395882258 + 104485552128z`. -/
def route10r54924 : Chain :=
  ⟨⟨32395882258, 104485552128⟩, 16,
    [⟨⟨11984942107, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r54924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32395882258 104485552128 :=
  path (face J) hinv route10r54924 (by decide +kernel)

/-- Row (2,10), `t = 54947 + 177147z`: buyer `32409448210 + 104485552128z`. -/
def route10r54947 : Chain :=
  ⟨⟨32409448210, 104485552128⟩, 16,
    [⟨⟨5994980434, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨17984941300, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨7202099602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r54947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32409448210 104485552128 :=
  path (face J) hinv route10r54947 (by decide +kernel)

/-- Row (2,10), `t = 55003 + 177147z`: buyer `32442478354 + 104485552128z`. -/
def route10r55003 : Chain :=
  ⟨⟨32442478354, 104485552128⟩, 16,
    [⟨⟨27004906027, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6001090228, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r55003_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32442478354 104485552128 :=
  path (face J) hinv route10r55003 (by decide +kernel)

/-- Row (2,10), `t = 55197 + 177147z`: buyer `32556904210 + 104485552128z`. -/
def route10r55197 : Chain :=
  ⟨⟨32556904210, 104485552128⟩, 16,
    [⟨⟨27469887922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4287328948, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨44659675, 143327232⟩, false, 16, 16⟩,
     ⟨⟨12044512603, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r55197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32556904210 104485552128 :=
  path (face J) hinv route10r55197 (by decide +kernel)

/-- Row (2,10), `t = 55469 + 177147z`: buyer `32717336338 + 104485552128z`. -/
def route10r55469 : Chain :=
  ⟨⟨32717336338, 104485552128⟩, 16,
    [⟨⟨27605252530, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24207729778, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7270519186, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r55469_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32717336338 104485552128 :=
  path (face J) hinv route10r55469 (by decide +kernel)

/-- Row (2,10), `t = 55627 + 177147z`: buyer `32810528530 + 104485552128z`. -/
def route10r55627 : Chain :=
  ⟨⟨32810528530, 104485552128⟩, 16,
    [⟨⟨24276683179, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r55627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32810528530 104485552128 :=
  path (face J) hinv route10r55627 (by decide +kernel)

/-- Row (2,10), `t = 55638 + 177147z`: buyer `32817016594 + 104485552128z`. -/
def route10r55638 : Chain :=
  ⟨⟨32817016594, 104485552128⟩, 16,
    [⟨⟨25929494587, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨6070370932, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9105556402, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨2276389099, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨27316669195, 86973087744⟩, true, 30, 30⟩], 16⟩

theorem row10r55638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32817016594 104485552128 :=
  path (face J) hinv route10r55638 (by decide +kernel)

/-- Row (2,10), `t = 55667 + 177147z`: buyer `32834121490 + 104485552128z`. -/
def route10r55667 : Chain :=
  ⟨⟨32834121490, 104485552128⟩, 16,
    [⟨⟨24294139732, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18220605076, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨9110302066, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7296471442, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r55667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32834121490 104485552128 :=
  path (face J) hinv route10r55667 (by decide +kernel)

/-- Row (2,10), `t = 55766 + 177147z`: buyer `32892514066 + 104485552128z`. -/
def route10r55766 : Chain :=
  ⟨⟨32892514066, 104485552128⟩, 16,
    [⟨⟨15611095540, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨30801951892, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨180480187, 573308928⟩, true, 18, 18⟩,
     ⟨⟨6084336178, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7309447570, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r55766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32892514066 104485552128 :=
  path (face J) hinv route10r55766 (by decide +kernel)

/-- Row (2,10), `t = 55805 + 177147z`: buyer `32915517202 + 104485552128z`. -/
def route10r55805 : Chain :=
  ⟨⟨32915517202, 104485552128⟩, 16,
    [⟨⟨27772467634, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24354364843, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5485919563, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨10274497714, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨24354364852, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r55805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32915517202 104485552128 :=
  path (face J) hinv route10r55805 (by decide +kernel)

/-- Row (2,10), `t = 55986 + 177147z`: buyer `33022275346 + 104485552128z`. -/
def route10r55986 : Chain :=
  ⟨⟨33022275346, 104485552128⟩, 16,
    [⟨⟨27862544818, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24433355755, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2174306194, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨9784377874, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨17394449563, 55037657088⟩, true, 23, 23⟩], 16⟩

theorem row10r55986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33022275346 104485552128 :=
  path (face J) hinv route10r55986 (by decide +kernel)

/-- Row (2,10), `t = 56000 + 177147z`: buyer `33030532882 + 104485552128z`. -/
def route10r56000 : Chain :=
  ⟨⟨33030532882, 104485552128⟩, 16,
    [⟨⟨27869512114, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6109866388, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨763733323, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨966599947, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨7340118418, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r56000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33030532882 104485552128 :=
  path (face J) hinv route10r56000 (by decide +kernel)

/-- Row (2,10), `t = 56016 + 177147z`: buyer `33039970066 + 104485552128z`. -/
def route10r56016 : Chain :=
  ⟨⟨33039970066, 104485552128⟩, 16,
    [⟨⟨27877474738, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13052827675, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨2900628370, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨10313345323, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨12223224091, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r56016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33039970066 104485552128 :=
  path (face J) hinv route10r56016 (by decide +kernel)

/-- Row (2,10), `t = 56025 + 177147z`: buyer `33045278482 + 104485552128z`. -/
def route10r56025 : Chain :=
  ⟨⟨33045278482, 104485552128⟩, 16,
    [⟨⟨17406566443, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨29373580756, 92876046336⟩, false, 19, 19⟩,
     ⟨⟨19582387147, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨11604377611, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3056296987, 9663676416⟩, true, 30, 30⟩], 16⟩

theorem row10r56025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33045278482 104485552128 :=
  path (face J) hinv route10r56025 (by decide +kernel)

/-- Row (2,10), `t = 56078 + 177147z`: buyer `33076539154 + 104485552128z`. -/
def route10r56078 : Chain :=
  ⟨⟨33076539154, 104485552128⟩, 16,
    [⟨⟨29401368139, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨483973138, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨24473505844, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r56078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33076539154 104485552128 :=
  path (face J) hinv route10r56078 (by decide +kernel)

/-- Row (2,10), `t = 56513 + 177147z`: buyer `33333112594 + 104485552128z`. -/
def route10r56513 : Chain :=
  ⟨⟨33333112594, 104485552128⟩, 16,
    [⟨⟨28124813746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12331672939, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨925919794, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨13168637074, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨7407358354, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r56513_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33333112594 104485552128 :=
  path (face J) hinv route10r56513 (by decide +kernel)

/-- Row (2,10), `t = 56558 + 177147z`: buyer `33359654674 + 104485552128z`. -/
def route10r56558 : Chain :=
  ⟨⟨33359654674, 104485552128⟩, 16,
    [⟨⟨24682984507, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7413256594, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r56558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33359654674 104485552128 :=
  path (face J) hinv route10r56558 (by decide +kernel)

/-- Row (2,10), `t = 56621 + 177147z`: buyer `33396813586 + 104485552128z`. -/
def route10r56621 : Chain :=
  ⟨⟨33396813586, 104485552128⟩, 16,
    [⟨⟨15850440820, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨24710478580, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3474911026, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨7421514130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r56621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33396813586 104485552128 :=
  path (face J) hinv route10r56621 (by decide +kernel)

/-- Row (2,10), `t = 56693 + 177147z`: buyer `33439280914 + 104485552128z`. -/
def route10r56693 : Chain :=
  ⟨⟨33439280914, 104485552128⟩, 16,
    [⟨⟨15870596212, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨24741900379, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨928868914, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨326187163, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1546368715, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨7430951314, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r56693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33439280914 104485552128 :=
  path (face J) hinv route10r56693 (by decide +kernel)

/-- Row (2,10), `t = 56746 + 177147z`: buyer `33470541586 + 104485552128z`. -/
def route10r56746 : Chain :=
  ⟨⟨33470541586, 104485552128⟩, 16,
    [⟨⟨28240769458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12382515154, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨26445860020, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨2321721586, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨6965164756, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨13930329556, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r56746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33470541586 104485552128 :=
  path (face J) hinv route10r56746 (by decide +kernel)

/-- Row (2,10), `t = 56897 + 177147z`: buyer `33559605010 + 104485552128z`. -/
def route10r56897 : Chain :=
  ⟨⟨33559605010, 104485552128⟩, 16,
    [⟨⟨29830760011, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨13967397460, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨24830928820, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r56897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33559605010 104485552128 :=
  path (face J) hinv route10r56897 (by decide +kernel)

/-- Row (2,10), `t = 56958 + 177147z`: buyer `33595584274 + 104485552128z`. -/
def route10r56958 : Chain :=
  ⟨⟨33595584274, 104485552128⟩, 16,
    [⟨⟨28346274226, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12428775028, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10486778932, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨17696439451, 55037657088⟩, true, 23, 23⟩], 16⟩

theorem row10r56958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33595584274 104485552128 :=
  path (face J) hinv route10r56958 (by decide +kernel)

/-- Row (2,10), `t = 57108 + 177147z`: buyer `33684057874 + 104485552128z`. -/
def route10r57108 : Chain :=
  ⟨⟨33684057874, 104485552128⟩, 16,
    [⟨⟨28420923826, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15771593620, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨3942898354, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨12461506075, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r57108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33684057874 104485552128 :=
  path (face J) hinv route10r57108 (by decide +kernel)

/-- Row (2,10), `t = 57206 + 177147z`: buyer `33741860626 + 104485552128z`. -/
def route10r57206 : Chain :=
  ⟨⟨33741860626, 104485552128⟩, 16,
    [⟨⟨12482890354, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3332529451, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨13330117810, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨7498191250, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r57206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33741860626 104485552128 :=
  path (face J) hinv route10r57206 (by decide +kernel)

/-- Row (2,10), `t = 57420 + 177147z`: buyer `33868082962 + 104485552128z`. -/
def route10r57420 : Chain :=
  ⟨⟨33868082962, 104485552128⟩, 16,
    [⟨⟨28576194994, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25059173275, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12529586539, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨55061659, 169869312⟩, true, 21, 21⟩,
     ⟨⟨14095784971, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r57420_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33868082962 104485552128 :=
  path (face J) hinv route10r57420 (by decide +kernel)

/-- Row (2,10), `t = 57495 + 177147z`: buyer `33912319762 + 104485552128z`. -/
def route10r57495 : Chain :=
  ⟨⟨33912319762, 104485552128⟩, 16,
    [⟨⟨28613519794, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10048094740, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨12545952139, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18818928244, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r57495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33912319762 104485552128 :=
  path (face J) hinv route10r57495 (by decide +kernel)

/-- Row (2,10), `t = 57557 + 177147z`: buyer `33948888850 + 104485552128z`. -/
def route10r57557 : Chain :=
  ⟨⟨33948888850, 104485552128⟩, 16,
    [⟨⟨28644374962, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7947796564, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨838244116, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨12559480498, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7544197522, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r57557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33948888850 104485552128 :=
  path (face J) hinv route10r57557 (by decide +kernel)

/-- Row (2,10), `t = 57638 + 177147z`: buyer `33996664594 + 104485552128z`. -/
def route10r57638 : Chain :=
  ⟨⟨33996664594, 104485552128⟩, 16,
    [⟨⟨28684685746, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6288577876, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨73693972, 226492416⟩, false, 23, 23⟩,
     ⟨⟨73694251, 226492416⟩, false, 23, 23⟩,
     ⟨⟨110541403, 339738624⟩, true, 22, 22⟩,
     ⟨⟨7554814354, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r57638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33996664594 104485552128 :=
  path (face J) hinv route10r57638 (by decide +kernel)

/-- Row (2,10), `t = 57788 + 177147z`: buyer `34085138194 + 104485552128z`. -/
def route10r57788 : Chain :=
  ⟨⟨34085138194, 104485552128⟩, 16,
    [⟨⟨25219773595, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r57788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34085138194 104485552128 :=
  path (face J) hinv route10r57788 (by decide +kernel)

/-- Row (2,10), `t = 57832 + 177147z`: buyer `34111090450 + 104485552128z`. -/
def route10r57832 : Chain :=
  ⟨⟨34111090450, 104485552128⟩, 16,
    [⟨⟨16189443316, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨12619487899, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1774615483, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨8983990900, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r57832_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34111090450 104485552128 :=
  path (face J) hinv route10r57832 (by decide +kernel)

/-- Row (2,10), `t = 58286 + 177147z`: buyer `34378870546 + 104485552128z`. -/
def route10r58286 : Chain :=
  ⟨⟨34378870546, 104485552128⟩, 16,
    [⟨⟨29007172018, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12718553851, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨3179638459, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨32193839323, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨7639749010, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r58286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34378870546 104485552128 :=
  path (face J) hinv route10r58286 (by decide +kernel)

/-- Row (2,10), `t = 58334 + 177147z`: buyer `34407182098 + 104485552128z`. -/
def route10r58334 : Chain :=
  ⟨⟨34407182098, 104485552128⟩, 16,
    [⟨⟨25458055579, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r58334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34407182098 104485552128 :=
  path (face J) hinv route10r58334 (by decide +kernel)

/-- Row (2,10), `t = 58725 + 177147z`: buyer `34637803282 + 104485552128z`. -/
def route10r58725 : Chain :=
  ⟨⟨34637803282, 104485552128⟩, 16,
    [⟨⟨12163618162, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨14416140043, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨285084811, 859963392⟩, false, 17, 17⟩,
     ⟨⟨3203586676, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r58725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34637803282 104485552128 :=
  path (face J) hinv route10r58725 (by decide +kernel)

/-- Row (2,10), `t = 58745 + 177147z`: buyer `34649599762 + 104485552128z`. -/
def route10r58745 : Chain :=
  ⟨⟨34649599762, 104485552128⟩, 16,
    [⟨⟨16445024884, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨25637421682, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7699911058, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r58745_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34649599762 104485552128 :=
  path (face J) hinv route10r58745 (by decide +kernel)

/-- Row (2,10), `t = 58790 + 177147z`: buyer `34676141842 + 104485552128z`. -/
def route10r58790 : Chain :=
  ⟨⟨34676141842, 104485552128⟩, 16,
    [⟨⟨29257994674, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32472216946, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨5412036187, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨30823237396, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨1603566226, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7705809298, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r58790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34676141842 104485552128 :=
  path (face J) hinv route10r58790 (by decide +kernel)

/-- Row (2,10), `t = 58860 + 177147z`: buyer `34717429522 + 104485552128z`. -/
def route10r58860 : Chain :=
  ⟨⟨34717429522, 104485552128⟩, 16,
    [⟨⟨24383160379, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨28898560180, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨3210951124, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨25687609588, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨19265706964, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r58860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34717429522 104485552128 :=
  path (face J) hinv route10r58860 (by decide +kernel)

/-- Row (2,10), `t = 58880 + 177147z`: buyer `34729226002 + 104485552128z`. -/
def route10r58880 : Chain :=
  ⟨⟨34729226002, 104485552128⟩, 16,
    [⟨⟨25696337563, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨7717605778, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r58880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34729226002 104485552128 :=
  path (face J) hinv route10r58880 (by decide +kernel)

/-- Row (2,10), `t = 59035 + 177147z`: buyer `34820648722 + 104485552128z`. -/
def route10r59035 : Chain :=
  ⟨⟨34820648722, 104485552128⟩, 16,
    [⟨⟨18341740891, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨905764978, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨25763981716, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r59035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34820648722 104485552128 :=
  path (face J) hinv route10r59035 (by decide +kernel)

/-- Row (2,10), `t = 59053 + 177147z`: buyer `34831265554 + 104485552128z`. -/
def route10r59053 : Chain :=
  ⟨⟨34831265554, 104485552128⟩, 16,
    [⟨⟨16531245172, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨12885918580, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨35834635, 107495424⟩, true, 14, 14⟩,
     ⟨⟨5436246898, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨24463111060, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r59053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34831265554 104485552128 :=
  path (face J) hinv route10r59053 (by decide +kernel)

/-- Row (2,10), `t = 59084 + 177147z`: buyer `34849550098 + 104485552128z`. -/
def route10r59084 : Chain :=
  ⟨⟨34849550098, 104485552128⟩, 16,
    [⟨⟨30977377867, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨25785365995, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r59084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34849550098 104485552128 :=
  path (face J) hinv route10r59084 (by decide +kernel)

/-- Row (2,10), `t = 59202 + 177147z`: buyer `34919149330 + 104485552128z`. -/
def route10r59202 : Chain :=
  ⟨⟨34919149330, 104485552128⟩, 16,
    [⟨⟨27590438971, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨6459215707, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r59202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34919149330 104485552128 :=
  path (face J) hinv route10r59202 (by decide +kernel)

/-- Row (2,10), `t = 59213 + 177147z`: buyer `34925637394 + 104485552128z`. -/
def route10r59213 : Chain :=
  ⟨⟨34925637394, 104485552128⟩, 16,
    [⟨⟨29468506546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25841663380, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2725487956, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨7761252754, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r59213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34925637394 104485552128 :=
  path (face J) hinv route10r59213 (by decide +kernel)

/-- Row (2,10), `t = 59427 + 177147z`: buyer `35051859730 + 104485552128z`. -/
def route10r59427 : Chain :=
  ⟨⟨35051859730, 104485552128⟩, 16,
    [⟨⟨18463531051, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨2735337835, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨6483763675, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2735337979, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨12967527979, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r59427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35051859730 104485552128 :=
  path (face J) hinv route10r59427 (by decide +kernel)

/-- Row (2,10), `t = 59521 + 177147z`: buyer `35107303186 + 104485552128z`. -/
def route10r59521 : Chain :=
  ⟨⟨35107303186, 104485552128⟩, 16,
    [⟨⟨18492735835, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1623504916, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2435257387, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨25976078866, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r59521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35107303186 104485552128 :=
  path (face J) hinv route10r59521 (by decide +kernel)

/-- Row (2,10), `t = 59607 + 177147z`: buyer `35158028050 + 104485552128z`. -/
def route10r59607 : Chain :=
  ⟨⟨35158028050, 104485552128⟩, 16,
    [⟨⟨27779182651, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨29265311764, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨10974491794, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨171476434, 509607936⟩, true, 21, 21⟩,
     ⟨⟨26013610459, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r59607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35158028050 104485552128 :=
  path (face J) hinv route10r59607 (by decide +kernel)

/-- Row (2,10), `t = 59627 + 177147z`: buyer `35169824530 + 104485552128z`. -/
def route10r59627 : Chain :=
  ⟨⟨35169824530, 104485552128⟩, 16,
    [⟨⟨26022338740, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨289463572, 859963392⟩, false, 17, 17⟩,
     ⟨⟨7815516562, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r59627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35169824530 104485552128 :=
  path (face J) hinv route10r59627 (by decide +kernel)

/-- Row (2,10), `t = 59820 + 177147z`: buyer `35283660562 + 104485552128z`. -/
def route10r59820 : Chain :=
  ⟨⟨35283660562, 104485552128⟩, 16,
    [⟨⟨29770588594, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29369887435, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨2753426962, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨26106566644, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9789962482, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r59820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35283660562 104485552128 :=
  path (face J) hinv route10r59820 (by decide +kernel)

/-- Row (2,10), `t = 59950 + 177147z`: buyer `35360337682 + 104485552128z`. -/
def route10r59950 : Chain :=
  ⟨⟨35360337682, 104485552128⟩, 16,
    [⟨⟨19622475316, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3031579, 8957952⟩, false, 12, 12⟩,
     ⟨⟨6540825106, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r59950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35360337682 104485552128 :=
  path (face J) hinv route10r59950 (by decide +kernel)

/-- Row (2,10), `t = 60219 + 177147z`: buyer `35519000338 + 104485552128z`. -/
def route10r60219 : Chain :=
  ⟨⟨35519000338, 104485552128⟩, 16,
    [⟨⟨26280695764, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1385896114, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨5543584219, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨29565782731, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r60219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35519000338 104485552128 :=
  path (face J) hinv route10r60219 (by decide +kernel)

/-- Row (2,10), `t = 60354 + 177147z`: buyer `35598626578 + 104485552128z`. -/
def route10r60354 : Chain :=
  ⟨⟨35598626578, 104485552128⟩, 16,
    [⟨⟨9375769963, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨26339611195, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2469338587, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3515913739, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨26339611636, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r60354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35598626578 104485552128 :=
  path (face J) hinv route10r60354 (by decide +kernel)

/-- Row (2,10), `t = 60378 + 177147z`: buyer `35612782354 + 104485552128z`. -/
def route10r60378 : Chain :=
  ⟨⟨35612782354, 104485552128⟩, 16,
    [⟨⟨30048285106, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13175042779, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨22232884699, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r60378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35612782354 104485552128 :=
  path (face J) hinv route10r60378 (by decide +kernel)

/-- Row (2,10), `t = 60446 + 177147z`: buyer `35652890386 + 104485552128z`. -/
def route10r60446 : Chain :=
  ⟨⟨35652890386, 104485552128⟩, 16,
    [⟨⟨26379761716, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6594940459, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨13189880980, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1565010226, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨7922864530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r60446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35652890386 104485552128 :=
  path (face J) hinv route10r60446 (by decide +kernel)

/-- Row (2,10), `t = 60519 + 177147z`: buyer `35695947538 + 104485552128z`. -/
def route10r60519 : Chain :=
  ⟨⟨35695947538, 104485552128⟩, 16,
    [⟨⟨30118455730, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10576577044, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨13205809963, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8356801618, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r60519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35695947538 104485552128 :=
  path (face J) hinv route10r60519 (by decide +kernel)

/-- Row (2,10), `t = 60627 + 177147z`: buyer `35759648530 + 104485552128z`. -/
def route10r60627 : Chain :=
  ⟨⟨35759648530, 104485552128⟩, 16,
    [⟨⟨30172203442, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10595451412, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨8371714708, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9922032244, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨26458752628, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r60627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35759648530 104485552128 :=
  path (face J) hinv route10r60627 (by decide +kernel)

/-- Row (2,10), `t = 60788 + 177147z`: buyer `35854610194 + 104485552128z`. -/
def route10r60788 : Chain :=
  ⟨⟨35854610194, 104485552128⟩, 16,
    [⟨⟨30252327346, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16787892466, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨995961394, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨4974190354, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨26529015115, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7967691154, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r60788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35854610194 104485552128 :=
  path (face J) hinv route10r60788 (by decide +kernel)

/-- Row (2,10), `t = 60840 + 177147z`: buyer `35885281042 + 104485552128z`. -/
def route10r60840 : Chain :=
  ⟨⟨35885281042, 104485552128⟩, 16,
    [⟨⟨9451267435, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨6637927060, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨12601689931, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨26551708786, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r60840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35885281042 104485552128 :=
  path (face J) hinv route10r60840 (by decide +kernel)

/-- Row (2,10), `t = 60972 + 177147z`: buyer `35963137810 + 104485552128z`. -/
def route10r60972 : Chain :=
  ⟨⟨35963137810, 104485552128⟩, 16,
    [⟨⟨7103829691, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨13304657620, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨73998226, 214990848⟩, false, 15, 15⟩,
     ⟨⟨26609315419, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r60972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35963137810 104485552128 :=
  path (face J) hinv route10r60972 (by decide +kernel)

/-- Row (2,10), `t = 60992 + 177147z`: buyer `35974934290 + 104485552128z`. -/
def route10r60992 : Chain :=
  ⟨⟨35974934290, 104485552128⟩, 16,
    [⟨⟨31977719371, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨26618043538, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3327255442, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨33688461556, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r60992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35974934290 104485552128 :=
  path (face J) hinv route10r60992 (by decide +kernel)

/-- Row (2,10), `t = 61371 + 177147z`: buyer `36198477586 + 104485552128z`. -/
def route10r61371 : Chain :=
  ⟨⟨36198477586, 104485552128⟩, 16,
    [⟨⟨19067510827, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨18099238834, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨10043791732, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6695861140, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r61371_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36198477586 104485552128 :=
  path (face J) hinv route10r61371 (by decide +kernel)

/-- Row (2,10), `t = 61400 + 177147z`: buyer `36215582482 + 104485552128z`. -/
def route10r61400 : Chain :=
  ⟨⟨36215582482, 104485552128⟩, 16,
    [⟨⟨30145613140, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6699025108, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨8047907218, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r61400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36215582482 104485552128 :=
  path (face J) hinv route10r61400 (by decide +kernel)

/-- Row (2,10), `t = 61670 + 177147z`: buyer `36374834962 + 104485552128z`. -/
def route10r61670 : Chain :=
  ⟨⟨36374834962, 104485552128⟩, 16,
    [⟨⟨30691266994, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26913932308, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1892385883, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨5046362290, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨8083296658, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r61670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36374834962 104485552128 :=
  path (face J) hinv route10r61670 (by decide +kernel)

/-- Row (2,10), `t = 61696 + 177147z`: buyer `36390170386 + 104485552128z`. -/
def route10r61696 : Chain :=
  ⟨⟨36390170386, 104485552128⟩, 16,
    [⟨⟨30704206258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26925279067, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3594090898, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨12778989940, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1419887755, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨34077306331, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r61696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36390170386 104485552128 :=
  path (face J) hinv route10r61696 (by decide +kernel)

/-- Row (2,10), `t = 61751 + 177147z`: buyer `36422610706 + 104485552128z`. -/
def route10r61751 : Chain :=
  ⟨⟨36422610706, 104485552128⟩, 16,
    [⟨⟨26949281842, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3368660212, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8093913490, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r61751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36422610706 104485552128 :=
  path (face J) hinv route10r61751 (by decide +kernel)

/-- Row (2,10), `t = 61791 + 177147z`: buyer `36446203666 + 104485552128z`. -/
def route10r61791 : Chain :=
  ⟨⟨36446203666, 104485552128⟩, 16,
    [⟨⟨28797000427, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨4266222283, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨112488283, 322486272⟩, true, 14, 14⟩,
     ⟨⟨26966738395, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r61791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36446203666 104485552128 :=
  path (face J) hinv route10r61791 (by decide +kernel)

/-- Row (2,10), `t = 61838 + 177147z`: buyer `36473925394 + 104485552128z`. -/
def route10r61838 : Chain :=
  ⟨⟨36473925394, 104485552128⟩, 16,
    [⟨⟨32421267019, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨13493624923, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r61838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36473925394 104485552128 :=
  path (face J) hinv route10r61838 (by decide +kernel)

/-- Row (2,10), `t = 61841 + 177147z`: buyer `36475694866 + 104485552128z`. -/
def route10r61841 : Chain :=
  ⟨⟨36475694866, 104485552128⟩, 16,
    [⟨⟨13494279547, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1013213746, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨34157395099, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r61841_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36475694866 104485552128 :=
  path (face J) hinv route10r61841 (by decide +kernel)

/-- Row (2,10), `t = 61857 + 177147z`: buyer `36485132050 + 104485552128z`. -/
def route10r61857 : Chain :=
  ⟨⟨36485132050, 104485552128⟩, 16,
    [⟨⟨19218505771, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨26995541707, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r61857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36485132050 104485552128 :=
  path (face J) hinv route10r61857 (by decide +kernel)

/-- Row (2,10), `t = 61859 + 177147z`: buyer `36486311698 + 104485552128z`. -/
def route10r61859 : Chain :=
  ⟨⟨36486311698, 104485552128⟩, 16,
    [⟨⟨30785325490, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20247310900, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨105454747, 301989888⟩, true, 25, 25⟩,
     ⟨⟨8541834004, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨12812751028, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8108069266, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r61859_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36486311698 104485552128 :=
  path (face J) hinv route10r61859 (by decide +kernel)

/-- Row (2,10), `t = 61872 + 177147z`: buyer `36493979410 + 104485552128z`. -/
def route10r61872 : Chain :=
  ⟨⟨36493979410, 104485552128⟩, 16,
    [⟨⟨28834749163, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨13501043956, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨27002087956, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6407722036, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r61872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36493979410 104485552128 :=
  path (face J) hinv route10r61872 (by decide +kernel)

/-- Row (2,10), `t = 61884 + 177147z`: buyer `36501057298 + 104485552128z`. -/
def route10r61884 : Chain :=
  ⟨⟨36501057298, 104485552128⟩, 16,
    [⟨⟨30383240500, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨13503662443, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r61884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36501057298 104485552128 :=
  path (face J) hinv route10r61884 (by decide +kernel)

/-- Row (2,10), `t = 62001 + 177147z`: buyer `36570066706 + 104485552128z`. -/
def route10r62001 : Chain :=
  ⟨⟨36570066706, 104485552128⟩, 16,
    [⟨⟨15220341739, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13529192212, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3382298164, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r62001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36570066706 104485552128 :=
  path (face J) hinv route10r62001 (by decide +kernel)

/-- Row (2,10), `t = 62237 + 177147z`: buyer `36709265170 + 104485552128z`. -/
def route10r62237 : Chain :=
  ⟨⟨36709265170, 104485552128⟩, 16,
    [⟨⟨30973442482, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6533460523, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨13580689492, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5729353588, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1697586139, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨8157614482, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r62237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36709265170 104485552128 :=
  path (face J) hinv route10r62237 (by decide +kernel)

/-- Row (2,10), `t = 62357 + 177147z`: buyer `36780044050 + 104485552128z`. -/
def route10r62357 : Chain :=
  ⟨⟨36780044050, 104485552128⟩, 16,
    [⟨⟨27213748651, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨22961600443, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨30615467275, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨15307733620, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r62357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36780044050 104485552128 :=
  path (face J) hinv route10r62357 (by decide +kernel)

/-- Row (2,10), `t = 62360 + 177147z`: buyer `36781813522 + 104485552128z`. -/
def route10r62360 : Chain :=
  ⟨⟨36781813522, 104485552128⟩, 16,
    [⟨⟨27215057899, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r62360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36781813522 104485552128 :=
  path (face J) hinv route10r62360 (by decide +kernel)

/-- Row (2,10), `t = 62467 + 177147z`: buyer `36844924690 + 104485552128z`. -/
def route10r62467 : Chain :=
  ⟨⟨36844924690, 104485552128⟩, 16,
    [⟨⟨17486946676, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨14556019627, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨7667368363, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨425964907, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨30669473458, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r62467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36844924690 104485552128 :=
  path (face J) hinv route10r62467 (by decide +kernel)

/-- Row (2,10), `t = 62489 + 177147z`: buyer `36857900818 + 104485552128z`. -/
def route10r62489 : Chain :=
  ⟨⟨36857900818, 104485552128⟩, 16,
    [⟨⟨31098853810, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27271355284, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10226758411, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3235810123, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨8190644626, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r62489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36857900818 104485552128 :=
  path (face J) hinv route10r62489 (by decide +kernel)

/-- Row (2,10), `t = 62604 + 177147z`: buyer `36925730578 + 104485552128z`. -/
def route10r62604 : Chain :=
  ⟨⟨36925730578, 104485552128⟩, 16,
    [⟨⟨29175885883, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨27321542875, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨3241765099, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5122789291, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r62604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36925730578 104485552128 :=
  path (face J) hinv route10r62604 (by decide +kernel)

/-- Row (2,10), `t = 62610 + 177147z`: buyer `36929269522 + 104485552128z`. -/
def route10r62610 : Chain :=
  ⟨⟨36929269522, 104485552128⟩, 16,
    [⟨⟨27324161371, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r62610_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36929269522 104485552128 :=
  path (face J) hinv route10r62610 (by decide +kernel)

/-- Row (2,10), `t = 62657 + 177147z`: buyer `36956991250 + 104485552128z`. -/
def route10r62657 : Chain :=
  ⟨⟨36956991250, 104485552128⟩, 16,
    [⟨⟨32850658891, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨13672336411, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r62657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36956991250 104485552128 :=
  path (face J) hinv route10r62657 (by decide +kernel)

/-- Row (2,10), `t = 62680 + 177147z`: buyer `36970557202 + 104485552128z`. -/
def route10r62680 : Chain :=
  ⟨⟨36970557202, 104485552128⟩, 16,
    [⟨⟨19474202971, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨5770134226, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9737101531, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨6838677586, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r62680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36970557202 104485552128 :=
  path (face J) hinv route10r62680 (by decide +kernel)

/-- Row (2,10), `t = 62696 + 177147z`: buyer `36979994386 + 104485552128z`. -/
def route10r62696 : Chain :=
  ⟨⟨36979994386, 104485552128⟩, 16,
    [⟨⟨31201870258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27361692955, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨4328705332, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨11543214196, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨15390952210, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8217776530, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r62696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36979994386 104485552128 :=
  path (face J) hinv route10r62696 (by decide +kernel)

/-- Row (2,10), `t = 62698 + 177147z`: buyer `36981174034 + 104485552128z`. -/
def route10r62698 : Chain :=
  ⟨⟨36981174034, 104485552128⟩, 16,
    [⟨⟨31202865586, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨25973060491, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨15391443250, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨38046475, 107495424⟩, false, 14, 14⟩,
     ⟨⟨6840641467, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨15391443259, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r62698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36981174034 104485552128 :=
  path (face J) hinv route10r62698 (by decide +kernel)

/-- Row (2,10), `t = 62751 + 177147z`: buyer `37012434706 + 104485552128z`. -/
def route10r62751 : Chain :=
  ⟨⟨37012434706, 104485552128⟩, 16,
    [⟨⟨17566448500, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨6846423931, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3851113330, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨27385695730, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r62751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37012434706 104485552128 :=
  path (face J) hinv route10r62751 (by decide +kernel)

/-- Row (2,10), `t = 63022 + 177147z`: buyer `37172277010 + 104485552128z`. -/
def route10r63022 : Chain :=
  ⟨⟨37172277010, 104485552128⟩, 16,
    [⟨⟨34809704299, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13053639115, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨13751981947, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r63022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37172277010 104485552128 :=
  path (face J) hinv route10r63022 (by decide +kernel)

/-- Row (2,10), `t = 63024 + 177147z`: buyer `37173456658 + 104485552128z`. -/
def route10r63024 : Chain :=
  ⟨⟨37173456658, 104485552128⟩, 16,
    [⟨⟨31365104050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4895270011, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨19581080050, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨6876209179, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r63024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37173456658 104485552128 :=
  path (face J) hinv route10r63024 (by decide +kernel)

/-- Row (2,10), `t = 63070 + 177147z`: buyer `37200588562 + 104485552128z`. -/
def route10r63070 : Chain :=
  ⟨⟨37200588562, 104485552128⟩, 16,
    [⟨⟨31387996594, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3870690715, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨172224946, 483729408⟩, true, 13, 13⟩,
     ⟨⟨10321841908, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3440613970, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r63070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37200588562 104485552128 :=
  path (face J) hinv route10r63070 (by decide +kernel)

/-- Row (2,10), `t = 63156 + 177147z`: buyer `37251313426 + 104485552128z`. -/
def route10r63156 : Chain :=
  ⟨⟨37251313426, 104485552128⟩, 16,
    [⟨⟨27562443355, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r63156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37251313426 104485552128 :=
  path (face J) hinv route10r63156 (by decide +kernel)

/-- Row (2,10), `t = 63248 + 177147z`: buyer `37305577234 + 104485552128z`. -/
def route10r63248 : Chain :=
  ⟨⟨37305577234, 104485552128⟩, 16,
    [⟨⟨31476580786, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8733633076, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨27602593291, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨27602593435, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨13100449618, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r63248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37305577234 104485552128 :=
  path (face J) hinv route10r63248 (by decide +kernel)

/-- Row (2,10), `t = 63249 + 177147z`: buyer `37306167058 + 104485552128z`. -/
def route10r63249 : Chain :=
  ⟨⟨37306167058, 104485552128⟩, 16,
    [⟨⟨8733771163, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13801514923, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r63249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37306167058 104485552128 :=
  path (face J) hinv route10r63249 (by decide +kernel)

/-- Row (2,10), `t = 63332 + 177147z`: buyer `37355122450 + 104485552128z`. -/
def route10r63332 : Chain :=
  ⟨⟨37355122450, 104485552128⟩, 16,
    [⟨⟨33204553291, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5182359787, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨20729439154, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨13819626100, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r63332_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37355122450 104485552128 :=
  path (face J) hinv route10r63332 (by decide +kernel)

/-- Row (2,10), `t = 63418 + 177147z`: buyer `37405847314 + 104485552128z`. -/
def route10r63418 : Chain :=
  ⟨⟨37405847314, 104485552128⟩, 16,
    [⟨⟨31561183666, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨13838391892, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6919195924, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨35028429490, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r63418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37405847314 104485552128 :=
  path (face J) hinv route10r63418 (by decide +kernel)

/-- Row (2,10), `t = 63426 + 177147z`: buyer `37410565906 + 104485552128z`. -/
def route10r63426 : Chain :=
  ⟨⟨37410565906, 104485552128⟩, 16,
    [⟨⟨17755405300, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨27680275099, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨27680275090, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11677616020, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨15570154747, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r63426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37410565906 104485552128 :=
  path (face J) hinv route10r63426 (by decide +kernel)

/-- Row (2,10), `t = 63616 + 177147z`: buyer `37522632466 + 104485552128z`. -/
def route10r63616 : Chain :=
  ⟨⟨37522632466, 104485552128⟩, 16,
    [⟨⟨3470399218, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨20822395339, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨308828251, 859963392⟩, false, 17, 17⟩,
     ⟨⟨27763193746, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r63616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37522632466 104485552128 :=
  path (face J) hinv route10r63616 (by decide +kernel)

/-- Row (2,10), `t = 63657 + 177147z`: buyer `37546815250 + 104485552128z`. -/
def route10r63657 : Chain :=
  ⟨⟨37546815250, 104485552128⟩, 16,
    [⟨⟨29666619451, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨13890543355, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r63657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37546815250 104485552128 :=
  path (face J) hinv route10r63657 (by decide +kernel)

/-- Row (2,10), `t = 63659 + 177147z`: buyer `37547994898 + 104485552128z`. -/
def route10r63659 : Chain :=
  ⟨⟨37547994898, 104485552128⟩, 16,
    [⟨⟨27781959538, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1648197307, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨8343998866, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r63659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37547994898 104485552128 :=
  path (face J) hinv route10r63659 (by decide +kernel)

/-- Row (2,10), `t = 63702 + 177147z`: buyer `37573357330 + 104485552128z`. -/
def route10r63702 : Chain :=
  ⟨⟨37573357330, 104485552128⟩, 16,
    [⟨⟨27800725339, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r63702_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37573357330 104485552128 :=
  path (face J) hinv route10r63702 (by decide +kernel)

/-- Row (2,10), `t = 63722 + 177147z`: buyer `37585153810 + 104485552128z`. -/
def route10r63722 : Chain :=
  ⟨⟨37585153810, 104485552128⟩, 16,
    [⟨⟨27809453620, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1955352187, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨11732113099, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8352256402, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r63722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37585153810 104485552128 :=
  path (face J) hinv route10r63722 (by decide +kernel)

/-- Row (2,10), `t = 63765 + 177147z`: buyer `37610516242 + 104485552128z`. -/
def route10r63765 : Chain :=
  ⟨⟨37610516242, 104485552128⟩, 16,
    [⟨⟨31733873074, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨35220090187, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6957054802, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨27828219412, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r63765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37610516242 104485552128 :=
  path (face J) hinv route10r63765 (by decide +kernel)

/-- Row (2,10), `t = 63828 + 177147z`: buyer `37647675154 + 104485552128z`. -/
def route10r63828 : Chain :=
  ⟨⟨37647675154, 104485552128⟩, 16,
    [⟨⟨31765225906, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8813721844, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨309857419, 859963392⟩, false, 17, 17⟩,
     ⟨⟨6963928372, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r63828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37647675154 104485552128 :=
  path (face J) hinv route10r63828 (by decide +kernel)

/-- Row (2,10), `t = 63875 + 177147z`: buyer `37675396882 + 104485552128z`. -/
def route10r63875 : Chain :=
  ⟨⟨37675396882, 104485552128⟩, 16,
    [⟨⟨17881096564, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨13938112468, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15680376532, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨8372310418, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r63875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37675396882 104485552128 :=
  path (face J) hinv route10r63875 (by decide +kernel)

/-- Row (2,10), `t = 63992 + 177147z`: buyer `37744406290 + 104485552128z`. -/
def route10r63992 : Chain :=
  ⟨⟨37744406290, 104485552128⟩, 16,
    [⟨⟨27927285364, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1048455730, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨10472732011, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨8387645842, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r63992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37744406290 104485552128 :=
  path (face J) hinv route10r63992 (by decide +kernel)

/-- Row (2,10), `t = 64059 + 177147z`: buyer `37783924498 + 104485552128z`. -/
def route10r64059 : Chain :=
  ⟨⟨37783924498, 104485552128⟩, 16,
    [⟨⟨29853965035, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨11195236882, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨13978262539, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13978262548, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r64059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37783924498 104485552128 :=
  path (face J) hinv route10r64059 (by decide +kernel)

/-- Row (2,10), `t = 64116 + 177147z`: buyer `37817544466 + 104485552128z`. -/
def route10r64116 : Chain :=
  ⟨⟨37817544466, 104485552128⟩, 16,
    [⟨⟨26560470187, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6995350171, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r64116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37817544466 104485552128 :=
  path (face J) hinv route10r64116 (by decide +kernel)

/-- Row (2,10), `t = 64151 + 177147z`: buyer `37838188306 + 104485552128z`. -/
def route10r64151 : Chain :=
  ⟨⟨37838188306, 104485552128⟩, 16,
    [⟨⟨33633945163, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨10498752946, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨1749792178, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13998337588, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r64151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37838188306 104485552128 :=
  path (face J) hinv route10r64151 (by decide +kernel)

/-- Row (2,10), `t = 64240 + 177147z`: buyer `37890682642 + 104485552128z`. -/
def route10r64240 : Chain :=
  ⟨⟨37890682642, 104485552128⟩, 16,
    [⟨⟨14017758004, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7008878836, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨37002619, 102036672⟩, true, 6, 6⟩,
     ⟨⟨23654966635, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r64240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37890682642 104485552128 :=
  path (face J) hinv route10r64240 (by decide +kernel)

/-- Row (2,10), `t = 64374 + 177147z`: buyer `37969719058 + 104485552128z`. -/
def route10r64374 : Chain :=
  ⟨⟨37969719058, 104485552128⟩, 16,
    [⟨⟨7500191419, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨37079803, 102036672⟩, false, 6, 6⟩,
     ⟨⟨7023498715, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7023498868, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r64374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37969719058 104485552128 :=
  path (face J) hinv route10r64374 (by decide +kernel)

/-- Row (2,10), `t = 64403 + 177147z`: buyer `37986823954 + 104485552128z`. -/
def route10r64403 : Chain :=
  ⟨⟨37986823954, 104485552128⟩, 16,
    [⟨⟨32051382706, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28106651467, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8893120276, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨28106651476, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r64403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37986823954 104485552128 :=
  path (face J) hinv route10r64403 (by decide +kernel)

/-- Row (2,10), `t = 64496 + 177147z`: buyer `38041677586 + 104485552128z`. -/
def route10r64496 : Chain :=
  ⟨⟨38041677586, 104485552128⟩, 16,
    [⟨⟨32097665458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7036809490, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3757202731, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨15028810930, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨8453706130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r64496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38041677586 104485552128 :=
  path (face J) hinv route10r64496 (by decide +kernel)

/-- Row (2,10), `t = 64614 + 177147z`: buyer `38111276818 + 104485552128z`. -/
def route10r64614 : Chain :=
  ⟨⟨38111276818, 104485552128⟩, 16,
    [⟨⟨14099367403, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r64614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38111276818 104485552128 :=
  path (face J) hinv route10r64614 (by decide +kernel)

/-- Row (2,10), `t = 64722 + 177147z`: buyer `38174977810 + 104485552128z`. -/
def route10r64722 : Chain :=
  ⟨⟨38174977810, 104485552128⟩, 16,
    [⟨⟨32210137522, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28245867499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13405753522, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8937169012, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10592200315, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r64722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38174977810 104485552128 :=
  path (face J) hinv route10r64722 (by decide +kernel)

/-- Row (2,10), `t = 64725 + 177147z`: buyer `38176747282 + 104485552128z`. -/
def route10r64725 : Chain :=
  ⟨⟨38176747282, 104485552128⟩, 16,
    [⟨⟨28247176756, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨496532404, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨28247176747, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r64725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38176747282 104485552128 :=
  path (face J) hinv route10r64725 (by decide +kernel)

/-- Row (2,10), `t = 64883 + 177147z`: buyer `38269939474 + 104485552128z`. -/
def route10r64883 : Chain :=
  ⟨⟨38269939474, 104485552128⟩, 16,
    [⟨⟨28316130139, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1493233426, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1259915698, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨8504430994, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r64883_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38269939474 104485552128 :=
  path (face J) hinv route10r64883 (by decide +kernel)

/-- Row (2,10), `t = 65034 + 177147z`: buyer `38359002898 + 104485552128z`. -/
def route10r65034 : Chain :=
  ⟨⟨38359002898, 104485552128⟩, 16,
    [⟨⟨30308347963, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨3547753579, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2993417083, 8153726976⟩, false, 25, 25⟩], 16⟩

theorem row10r65034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38359002898 104485552128 :=
  path (face J) hinv route10r65034 (by decide +kernel)

/-- Row (2,10), `t = 65081 + 177147z`: buyer `38386724626 + 104485552128z`. -/
def route10r65081 : Chain :=
  ⟨⟨38386724626, 104485552128⟩, 16,
    [⟨⟨32388798898, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8097199723, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨28402540084, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3994106644, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨22214539, 60466176⟩, true, 10, 10⟩,
     ⟨⟨14201269723, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8530383250, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r65081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38386724626 104485552128 :=
  path (face J) hinv route10r65081 (by decide +kernel)

/-- Row (2,10), `t = 65160 + 177147z`: buyer `38433320722 + 104485552128z`. -/
def route10r65160 : Chain :=
  ⟨⟨38433320722, 104485552128⟩, 16,
    [⟨⟨11996866459, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨14218508395, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r65160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38433320722 104485552128 :=
  path (face J) hinv route10r65160 (by decide +kernel)

/-- Row (2,10), `t = 65193 + 177147z`: buyer `38452784914 + 104485552128z`. -/
def route10r65193 : Chain :=
  ⟨⟨38452784914, 104485552128⟩, 16,
    [⟨⟨30382447339, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨8001961435, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨24005884402, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨14225709268, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7112854612, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r65193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38452784914 104485552128 :=
  path (face J) hinv route10r65193 (by decide +kernel)

/-- Row (2,10), `t = 65208 + 177147z`: buyer `38461632274 + 104485552128z`. -/
def route10r65208 : Chain :=
  ⟨⟨38461632274, 104485552128⟩, 16,
    [⟨⟨18254251252, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨24011407675, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨7114491163, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r65208_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38461632274 104485552128 :=
  path (face J) hinv route10r65208 (by decide +kernel)

/-- Row (2,10), `t = 65213 + 177147z`: buyer `38464581394 + 104485552128z`. -/
def route10r65213 : Chain :=
  ⟨⟨38464581394, 104485552128⟩, 16,
    [⟨⟨34190739019, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨37563067, 102036672⟩, false, 6, 6⟩,
     ⟨⟨10672554772, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨28460146708, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨20261178676, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r65213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38464581394 104485552128 :=
  path (face J) hinv route10r65213 (by decide +kernel)

/-- Row (2,10), `t = 65297 + 177147z`: buyer `38514126610 + 104485552128z`. -/
def route10r65297 : Chain :=
  ⟨⟨38514126610, 104485552128⟩, 16,
    [⟨⟨28496805490, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3005522452, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3562100596, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨37611451, 102036672⟩, true, 6, 6⟩,
     ⟨⟨8558694802, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r65297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38514126610 104485552128 :=
  path (face J) hinv route10r65297 (by decide +kernel)

/-- Row (2,10), `t = 65522 + 177147z`: buyer `38646837010 + 104485552128z`. -/
def route10r65522 : Chain :=
  ⟨⟨38646837010, 104485552128⟩, 16,
    [⟨⟨14297499307, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8588186002, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r65522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38646837010 104485552128 :=
  path (face J) hinv route10r65522 (by decide +kernel)

/-- Row (2,10), `t = 65544 + 177147z`: buyer `38659813138 + 104485552128z`. -/
def route10r65544 : Chain :=
  ⟨⟨38659813138, 104485552128⟩, 16,
    [⟨⟨28604599723, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r65544_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38659813138 104485552128 :=
  path (face J) hinv route10r65544 (by decide +kernel)

/-- Row (2,10), `t = 65644 + 177147z`: buyer `38718795538 + 104485552128z`. -/
def route10r65644 : Chain :=
  ⟨⟨38718795538, 104485552128⟩, 16,
    [⟨⟨36257930155, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4028658859, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨7162060276, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨32229271252, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r65644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38718795538 104485552128 :=
  path (face J) hinv route10r65644 (by decide +kernel)

/-- Row (2,10), `t = 65662 + 177147z`: buyer `38729412370 + 104485552128z`. -/
def route10r65662 : Chain :=
  ⟨⟨38729412370, 104485552128⟩, 16,
    [⟨⟨32677941682, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨36267872203, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨3582012052, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨28656096562, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r65662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38729412370 104485552128 :=
  path (face J) hinv route10r65662 (by decide +kernel)

/-- Row (2,10), `t = 65666 + 177147z`: buyer `38731771666 + 104485552128z`. -/
def route10r65666 : Chain :=
  ⟨⟨38731771666, 104485552128⟩, 16,
    [⟨⟨32679932338, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6893423227, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨14328921106, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1075882546, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨15301440658, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨8607060370, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r65666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38731771666 104485552128 :=
  path (face J) hinv route10r65666 (by decide +kernel)

/-- Row (2,10), `t = 65697 + 177147z`: buyer `38750056210 + 104485552128z`. -/
def route10r65697 : Chain :=
  ⟨⟨38750056210, 104485552128⟩, 16,
    [⟨⟨32695359922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5102888059, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨10751763979, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨566987563, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨14335685524, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r65697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38750056210 104485552128 :=
  path (face J) hinv route10r65697 (by decide +kernel)

/-- Row (2,10), `t = 65938 + 177147z`: buyer `38892203794 + 104485552128z`. -/
def route10r65938 : Chain :=
  ⟨⟨38892203794, 104485552128⟩, 16,
    [⟨⟨32815296946, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10243214164, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4046701780, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨13657618891, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7194136699, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r65938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38892203794 104485552128 :=
  path (face J) hinv route10r65938 (by decide +kernel)

/-- Row (2,10), `t = 65946 + 177147z`: buyer `38896922386 + 104485552128z`. -/
def route10r65946 : Chain :=
  ⟨⟨38896922386, 104485552128⟩, 16,
    [⟨⟨32819278258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28780038100, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10792514107, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨13659275899, 36691771392⟩, false, 24, 24⟩], 16⟩

theorem row10r65946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38896922386 104485552128 :=
  path (face J) hinv route10r65946 (by decide +kernel)

/-- Row (2,10), `t = 65972 + 177147z`: buyer `38912257810 + 104485552128z`. -/
def route10r65972 : Chain :=
  ⟨⟨38912257810, 104485552128⟩, 16,
    [⟨⟨32832217522, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨28791384859, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3242688148, 8707129344⟩, true, 14, 14⟩,
     ⟨⟨32390308180, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨8097577012, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨8647168402, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r65972_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38912257810 104485552128 :=
  path (face J) hinv route10r65972 (by decide +kernel)

/-- Row (2,10), `t = 66012 + 177147z`: buyer `38935850770 + 104485552128z`. -/
def route10r66012 : Chain :=
  ⟨⟨38935850770, 104485552128⟩, 16,
    [⟨⟨23073096754, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨28808840971, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5401657684, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨7202210356, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r66012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38935850770 104485552128 :=
  path (face J) hinv route10r66012 (by decide +kernel)

/-- Row (2,10), `t = 66116 + 177147z`: buyer `38997192466 + 104485552128z`. -/
def route10r66116 : Chain :=
  ⟨⟨38997192466, 104485552128⟩, 16,
    [⟨⟨28854228466, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3423621835, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨8666042770, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r66116_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38997192466 104485552128 :=
  path (face J) hinv route10r66116 (by decide +kernel)

/-- Row (2,10), `t = 66179 + 177147z`: buyer `39034351378 + 104485552128z`. -/
def route10r66179 : Chain :=
  ⟨⟨39034351378, 104485552128⟩, 16,
    [⟨⟨28881722548, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12184476724, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨8674300306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r66179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39034351378 104485552128 :=
  path (face J) hinv route10r66179 (by decide +kernel)

/-- Row (2,10), `t = 66206 + 177147z`: buyer `39050276626 + 104485552128z`. -/
def route10r66206 : Chain :=
  ⟨⟨39050276626, 104485552128⟩, 16,
    [⟨⟨14446752859, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8677839250, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r66206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39050276626 104485552128 :=
  path (face J) hinv route10r66206 (by decide +kernel)

/-- Row (2,10), `t = 66341 + 177147z`: buyer `39129902866 + 104485552128z`. -/
def route10r66341 : Chain :=
  ⟨⟨39129902866, 104485552128⟩, 16,
    [⟨⟨14476210795, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8695533970, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r66341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39129902866 104485552128 :=
  path (face J) hinv route10r66341 (by decide +kernel)

/-- Row (2,10), `t = 66463 + 177147z`: buyer `39201861394 + 104485552128z`. -/
def route10r66463 : Chain :=
  ⟨⟨39201861394, 104485552128⟩, 16,
    [⟨⟨33076570546, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7251416020, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5438562004, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨32631372082, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨30974310235, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r66463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39201861394 104485552128 :=
  path (face J) hinv route10r66463 (by decide +kernel)

/-- Row (2,10), `t = 66476 + 177147z`: buyer `39209529106 + 104485552128z`. -/
def route10r66476 : Chain :=
  ⟨⟨39209529106, 104485552128⟩, 16,
    [⟨⟨33083040178, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14505668731, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1089153586, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨15490184338, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨8713228690, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r66476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39209529106 104485552128 :=
  path (face J) hinv route10r66476 (by decide +kernel)

/-- Row (2,10), `t = 66488 + 177147z`: buyer `39216606994 + 104485552128z`. -/
def route10r66488 : Chain :=
  ⟨⟨39216606994, 104485552128⟩, 16,
    [⟨⟨33089012146, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27543076507, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨6120683668, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4080455794, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14508287218, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r66488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39216606994 104485552128 :=
  path (face J) hinv route10r66488 (by decide +kernel)

/-- Row (2,10), `t = 66613 + 177147z`: buyer `39290334994 + 104485552128z`. -/
def route10r66613 : Chain :=
  ⟨⟨39290334994, 104485552128⟩, 16,
    [⟨⟨27594858043, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨29071126171, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r66613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39290334994 104485552128 :=
  path (face J) hinv route10r66613 (by decide +kernel)

/-- Row (2,10), `t = 66789 + 177147z`: buyer `39394144018 + 104485552128z`. -/
def route10r66789 : Chain :=
  ⟨⟨39394144018, 104485552128⟩, 16,
    [⟨⟨33238809010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24593570164, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨14573967508, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r66789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39394144018 104485552128 :=
  path (face J) hinv route10r66789 (by decide +kernel)

/-- Row (2,10), `t = 66881 + 177147z`: buyer `39448407826 + 104485552128z`. -/
def route10r66881 : Chain :=
  ⟨⟨39448407826, 104485552128⟩, 16,
    [⟨⟨14594042548, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4104574507, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨513071794, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨8766312850, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r66881_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39448407826 104485552128 :=
  path (face J) hinv route10r66881 (by decide +kernel)

/-- Row (2,10), `t = 66935 + 177147z`: buyer `39480258322 + 104485552128z`. -/
def route10r66935 : Chain :=
  ⟨⟨39480258322, 104485552128⟩, 16,
    [⟨⟨33311467954, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7302912859, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20796185458, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨8773390738, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r66935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39480258322 104485552128 :=
  path (face J) hinv route10r66935 (by decide +kernel)

/-- Row (2,10), `t = 66939 + 177147z`: buyer `39482617618 + 104485552128z`. -/
def route10r66939 : Chain :=
  ⟨⟨39482617618, 104485552128⟩, 16,
    [⟨⟨33313458610, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14606698546, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18486602866, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨24648803803, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r66939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39482617618 104485552128 :=
  path (face J) hinv route10r66939 (by decide +kernel)

/-- Row (2,10), `t = 67070 + 177147z`: buyer `39559884562 + 104485552128z`. -/
def route10r67070 : Chain :=
  ⟨⟨39559884562, 104485552128⟩, 16,
    [⟨⟨18775492084, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨29270567314, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3087130132, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨8791085458, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r67070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39559884562 104485552128 :=
  path (face J) hinv route10r67070 (by decide +kernel)

/-- Row (2,10), `t = 67104 + 177147z`: buyer `39579938578 + 104485552128z`. -/
def route10r67104 : Chain :=
  ⟨⟨39579938578, 104485552128⟩, 16,
    [⟨⟨33395573170, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5212172980, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨144782587, 382205952⟩, false, 19, 19⟩,
     ⟨⟨2745506836, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨7321351348, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r67104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39579938578 104485552128 :=
  path (face J) hinv route10r67104 (by decide +kernel)

/-- Row (2,10), `t = 67222 + 177147z`: buyer `39649537810 + 104485552128z`. -/
def route10r67222 : Chain :=
  ⟨⟨39649537810, 104485552128⟩, 16,
    [⟨⟨29336902228, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2750334580, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨24753011122, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨18564758443, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r67222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39649537810 104485552128 :=
  path (face J) hinv route10r67222 (by decide +kernel)

/-- Row (2,10), `t = 67295 + 177147z`: buyer `39692594962 + 104485552128z`. -/
def route10r67295 : Chain :=
  ⟨⟨39692594962, 104485552128⟩, 16,
    [⟨⟨33490626994, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14684380219, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8820576658, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r67295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39692594962 104485552128 :=
  path (face J) hinv route10r67295 (by decide +kernel)

/-- Row (2,10), `t = 67304 + 177147z`: buyer `39697903378 + 104485552128z`. -/
def route10r67304 : Chain :=
  ⟨⟨39697903378, 104485552128⟩, 16,
    [⟨⟨18840997108, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨14686344082, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1742569147, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨8821756306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r67304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39697903378 104485552128 :=
  path (face J) hinv route10r67304 (by decide +kernel)

/-- Row (2,10), `t = 67313 + 177147z`: buyer `39703211794 + 104485552128z`. -/
def route10r67313 : Chain :=
  ⟨⟨39703211794, 104485552128⟩, 16,
    [⟨⟨33048692884, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨3672076987, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8822935954, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r67313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39703211794 104485552128 :=
  path (face J) hinv route10r67313 (by decide +kernel)

/-- Row (2,10), `t = 67410 + 177147z`: buyer `39760424722 + 104485552128z`. -/
def route10r67410 : Chain :=
  ⟨⟨39760424722, 104485552128⟩, 16,
    [⟨⟨33547858354, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨24822237403, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨109082098, 286654464⟩, true, 17, 17⟩,
     ⟨⟨193923730, 509607936⟩, false, 21, 21⟩,
     ⟨⟨7354737010, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r67410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39760424722 104485552128 :=
  path (face J) hinv route10r67410 (by decide +kernel)

/-- Row (2,10), `t = 67466 + 177147z`: buyer `39793454866 + 104485552128z`. -/
def route10r67466 : Chain :=
  ⟨⟨39793454866, 104485552128⟩, 16,
    [⟨⟨7360846804, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨388169659, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨5520635083, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨8842989970, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r67466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39793454866 104485552128 :=
  path (face J) hinv route10r67466 (by decide +kernel)

/-- Row (2,10), `t = 67478 + 177147z`: buyer `39800532754 + 104485552128z`. -/
def route10r67478 : Chain :=
  ⟨⟨39800532754, 104485552128⟩, 16,
    [⟨⟨9317728747, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨29448624187, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r67478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39800532754 104485552128 :=
  path (face J) hinv route10r67478 (by decide +kernel)

/-- Row (2,10), `t = 67597 + 177147z`: buyer `39870721810 + 104485552128z`. -/
def route10r67597 : Chain :=
  ⟨⟨39870721810, 104485552128⟩, 16,
    [⟨⟨33640921522, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7000620562, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨921892411, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨22125418075, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨31502792539, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r67597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39870721810 104485552128 :=
  path (face J) hinv route10r67597 (by decide +kernel)

/-- Row (2,10), `t = 67700 + 177147z`: buyer `39931473682 + 104485552128z`. -/
def route10r67700 : Chain :=
  ⟨⟨39931473682, 104485552128⟩, 16,
    [⟨⟨14772754036, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨29545508107, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22159131058, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨4674191707, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨8873660818, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r67700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39931473682 104485552128 :=
  path (face J) hinv route10r67700 (by decide +kernel)

/-- Row (2,10), `t = 67705 + 177147z`: buyer `39934422802 + 104485552128z`. -/
def route10r67705 : Chain :=
  ⟨⟨39934422802, 104485552128⟩, 16,
    [⟨⟨21035416123, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨29547690139, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r67705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39934422802 104485552128 :=
  path (face J) hinv route10r67705 (by decide +kernel)

/-- Row (2,10), `t = 67728 + 177147z`: buyer `39947988754 + 104485552128z`. -/
def route10r67728 : Chain :=
  ⟨⟨39947988754, 104485552128⟩, 16,
    [⟨⟨33706115506, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨3694715956, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11084148658, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨16626221524, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨39011707, 102036672⟩, true, 6, 6⟩,
     ⟨⟨29557727659, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r67728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39947988754 104485552128 :=
  path (face J) hinv route10r67728 (by decide +kernel)

/-- Row (2,10), `t = 67840 + 177147z`: buyer `40014049042 + 104485552128z`. -/
def route10r67840 : Chain :=
  ⟨⟨40014049042, 104485552128⟩, 16,
    [⟨⟨29606606011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29606606002, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨37470860722, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨31616038747, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r67840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40014049042 104485552128 :=
  path (face J) hinv route10r67840 (by decide +kernel)

/-- Row (2,10), `t = 67867 + 177147z`: buyer `40029974290 + 104485552128z`. -/
def route10r67867 : Chain :=
  ⟨⟨40029974290, 104485552128⟩, 16,
    [⟨⟨12495257938, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨7404597298, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22213791892, 57982058496⟩, false, 31, 31⟩], 16⟩

theorem row10r67867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40029974290 104485552128 :=
  path (face J) hinv route10r67867 (by decide +kernel)

/-- Row (2,10), `t = 67906 + 177147z`: buyer `40052977426 + 104485552128z`. -/
def route10r67906 : Chain :=
  ⟨⟨40052977426, 104485552128⟩, 16,
    [⟨⟨28130486203, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨5556639250, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨29635409332, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r67906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40052977426 104485552128 :=
  path (face J) hinv route10r67906 (by decide +kernel)

/-- Row (2,10), `t = 68105 + 177147z`: buyer `40170352402 + 104485552128z`. -/
def route10r68105 : Chain :=
  ⟨⟨40170352402, 104485552128⟩, 16,
    [⟨⟨33893734834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33437537650, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6695058763, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨7430563954, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨696615346, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨8926744978, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r68105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40170352402 104485552128 :=
  path (face J) hinv route10r68105 (by decide +kernel)

/-- Row (2,10), `t = 68257 + 177147z`: buyer `40260005650 + 104485552128z`. -/
def route10r68257 : Chain :=
  ⟨⟨40260005650, 104485552128⟩, 16,
    [⟨⟨29788590610, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨124259275, 322486272⟩, false, 14, 14⟩,
     ⟨⟨37701184987, 97844723712⟩, false, 27, 27⟩], 16⟩

theorem row10r68257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40260005650 104485552128 :=
  path (face J) hinv route10r68257 (by decide +kernel)

/-- Row (2,10), `t = 68285 + 177147z`: buyer `40276520722 + 104485552128z`. -/
def route10r68285 : Chain :=
  ⟨⟨40276520722, 104485552128⟩, 16,
    [⟨⟨7450202548, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1325975986, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨8950337938, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r68285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40276520722 104485552128 :=
  path (face J) hinv route10r68285 (by decide +kernel)

/-- Row (2,10), `t = 68357 + 177147z`: buyer `40318988050 + 104485552128z`. -/
def route10r68357 : Chain :=
  ⟨⟨40318988050, 104485552128⟩, 16,
    [⟨⟨34019146162, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29832231988, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14916115378, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨248882635, 644972544⟩, true, 15, 15⟩,
     ⟨⟨8959775122, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r68357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40318988050 104485552128 :=
  path (face J) hinv route10r68357 (by decide +kernel)

/-- Row (2,10), `t = 68374 + 177147z`: buyer `40329015058 + 104485552128z`. -/
def route10r68374 : Chain :=
  ⟨⟨40329015058, 104485552128⟩, 16,
    [⟨⟨34027606450, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7459912756, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨140031307, 362797056⟩, true, 11, 11⟩,
     ⟨⟨3729956338, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12588602779, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r68374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40329015058 104485552128 :=
  path (face J) hinv route10r68374 (by decide +kernel)

/-- Row (2,10), `t = 68407 + 177147z`: buyer `40348479250 + 104485552128z`. -/
def route10r68407 : Chain :=
  ⟨⟨40348479250, 104485552128⟩, 16,
    [⟨⟨34044029362, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7463513170, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨33585809266, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨31880279899, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r68407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40348479250 104485552128 :=
  path (face J) hinv route10r68407 (by decide +kernel)

/-- Row (2,10), `t = 68524 + 177147z`: buyer `40417488658 + 104485552128z`. -/
def route10r68524 : Chain :=
  ⟨⟨40417488658, 104485552128⟩, 16,
    [⟨⟨34102256050, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29905113106, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15967402930, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨10644935284, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r68524_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40417488658 104485552128 :=
  path (face J) hinv route10r68524 (by decide +kernel)

/-- Row (2,10), `t = 68700 + 177147z`: buyer `40521297682 + 104485552128z`. -/
def route10r68700 : Chain :=
  ⟨⟨40521297682, 104485552128⟩, 16,
    [⟨⟨34189844914, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12006310420, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨10672275979, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2371616884, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨14990960980, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r68700_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40521297682 104485552128 :=
  path (face J) hinv route10r68700 (by decide +kernel)

/-- Row (2,10), `t = 68771 + 177147z`: buyer `40563175186 + 104485552128z`. -/
def route10r68771 : Chain :=
  ⟨⟨40563175186, 104485552128⟩, 16,
    [⟨⟨30012907348, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3561101812, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨12661695307, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1335413170, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨9014038930, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r68771_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40563175186 104485552128 :=
  path (face J) hinv route10r68771 (by decide +kernel)

/-- Row (2,10), `t = 68789 + 177147z`: buyer `40573792018 + 104485552128z`. -/
def route10r68789 : Chain :=
  ⟨⟨40573792018, 104485552128⟩, 16,
    [⟨⟨15010381396, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28496271124, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨28496271115, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9016398226, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r68789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40573792018 104485552128 :=
  path (face J) hinv route10r68789 (by decide +kernel)

/-- Row (2,10), `t = 68936 + 177147z`: buyer `40660496146 + 104485552128z`. -/
def route10r68936 : Chain :=
  ⟨⟨40660496146, 104485552128⟩, 16,
    [⟨⟨34307293618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21417874507, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨376486075, 967458816⟩, false, 14, 14⟩,
     ⟨⟨793254610, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨15042457819, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25384147570, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r68936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40660496146 104485552128 :=
  path (face J) hinv route10r68936 (by decide +kernel)

/-- Row (2,10), `t = 69047 + 177147z`: buyer `40725966610 + 104485552128z`. -/
def route10r69047 : Chain :=
  ⟨⟨40725966610, 104485552128⟩, 16,
    [⟨⟨36200859211, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨2383595668, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨30133357579, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r69047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40725966610 104485552128 :=
  path (face J) hinv route10r69047 (by decide +kernel)

/-- Row (2,10), `t = 69165 + 177147z`: buyer `40795565842 + 104485552128z`. -/
def route10r69165 : Chain :=
  ⟨⟨40795565842, 104485552128⟩, 16,
    [⟨⟨34421258674, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨11319320404, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨30184854580, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨30184854571, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3773106802, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r69165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40795565842 104485552128 :=
  path (face J) hinv route10r69165 (by decide +kernel)

/-- Row (2,10), `t = 69246 + 177147z`: buyer `40843341586 + 104485552128z`. -/
def route10r69246 : Chain :=
  ⟨⟨40843341586, 104485552128⟩, 16,
    [⟨⟨32271282235, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨16998864715, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨15110101972, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r69246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40843341586 104485552128 :=
  path (face J) hinv route10r69246 (by decide +kernel)

/-- Row (2,10), `t = 69343 + 177147z`: buyer `40900554514 + 104485552128z`. -/
def route10r69343 : Chain :=
  ⟨⟨40900554514, 104485552128⟩, 16,
    [⟨⟨12767007412, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨3782817019, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨30262536091, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r69343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40900554514 104485552128 :=
  path (face J) hinv route10r69343 (by decide +kernel)

/-- Row (2,10), `t = 69455 + 177147z`: buyer `40966614802 + 104485552128z`. -/
def route10r69455 : Chain :=
  ⟨⟨40966614802, 104485552128⟩, 16,
    [⟨⟨30311414443, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9103692178, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r69455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40966614802 104485552128 :=
  path (face J) hinv route10r69455 (by decide +kernel)

/-- Row (2,10), `t = 69587 + 177147z`: buyer `41044471570 + 104485552128z`. -/
def route10r69587 : Chain :=
  ⟨⟨41044471570, 104485552128⟩, 16,
    [⟨⟨36483974731, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5694191371, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨30369021067, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨21620133172, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r69587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41044471570 104485552128 :=
  path (face J) hinv route10r69587 (by decide +kernel)

/-- Row (2,10), `t = 69792 + 177147z`: buyer `41165385490 + 104485552128z`. -/
def route10r69792 : Chain :=
  ⟨⟨41165385490, 104485552128⟩, 16,
    [⟨⟨24394302514, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨237956914, 603979776⟩, true, 26, 26⟩,
     ⟨⟨15229242964, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r69792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41165385490 104485552128 :=
  path (face J) hinv route10r69792 (by decide +kernel)

/-- Row (2,10), `t = 69867 + 177147z`: buyer `41209622290 + 104485552128z`. -/
def route10r69867 : Chain :=
  ⟨⟨41209622290, 104485552128⟩, 16,
    [⟨⟨34770618802, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16280344603, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨3617854354, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5717103211, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨7622804242, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r69867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41209622290 104485552128 :=
  path (face J) hinv route10r69867 (by decide +kernel)

/-- Row (2,10), `t = 69923 + 177147z`: buyer `41242652434 + 104485552128z`. -/
def route10r69923 : Chain :=
  ⟨⟨41242652434, 104485552128⟩, 16,
    [⟨⟨7628914036, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4291264180, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1810377010, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨9165033874, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r69923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41242652434 104485552128 :=
  path (face J) hinv route10r69923 (by decide +kernel)

/-- Row (2,10), `t = 69935 + 177147z`: buyer `41249730322 + 104485552128z`. -/
def route10r69935 : Chain :=
  ⟨⟨41249730322, 104485552128⟩, 16,
    [⟨⟨30520893115, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19314002674, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r69935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41249730322 104485552128 :=
  path (face J) hinv route10r69935 (by decide +kernel)

/-- Row (2,10), `t = 70067 + 177147z`: buyer `41327587090 + 104485552128z`. -/
def route10r70067 : Chain :=
  ⟨⟨41327587090, 104485552128⟩, 16,
    [⟨⟨34870151602, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨30578499739, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2721158002, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨12900304306, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨9183908242, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r70067_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41327587090 104485552128 :=
  path (face J) hinv route10r70067 (by decide +kernel)

/-- Row (2,10), `t = 70477 + 177147z`: buyer `41569414930 + 104485552128z`. -/
def route10r70477 : Chain :=
  ⟨⟨41569414930, 104485552128⟩, 16,
    [⟨⟨35074193842, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38927371627, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨10948323259, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨30757429387, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨12975790546, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r70477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41569414930 104485552128 :=
  path (face J) hinv route10r70477 (by decide +kernel)

/-- Row (2,10), `t = 70527 + 177147z`: buyer `41598906130 + 104485552128z`. -/
def route10r70527 : Chain :=
  ⟨⟨41598906130, 104485552128⟩, 16,
    [⟨⟨30779250139, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨34626656404, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r70527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41598906130 104485552128 :=
  path (face J) hinv route10r70527 (by decide +kernel)

/-- Row (2,10), `t = 70686 + 177147z`: buyer `41692688146 + 104485552128z`. -/
def route10r70686 : Chain :=
  ⟨⟨41692688146, 104485552128⟩, 16,
    [⟨⟨35178205618, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨26028539947, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨40715515, 102036672⟩, false, 6, 6⟩,
     ⟨⟨2440175563, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨7712159986, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r70686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41692688146 104485552128 :=
  path (face J) hinv route10r70686 (by decide +kernel)

/-- Row (2,10), `t = 70764 + 177147z`: buyer `41738694418 + 104485552128z`. -/
def route10r70764 : Chain :=
  ⟨⟨41738694418, 104485552128⟩, 16,
    [⟨⟨5496453586, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨15441340114, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r70764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41738694418 104485552128 :=
  path (face J) hinv route10r70764 (by decide +kernel)

/-- Row (2,10), `t = 70814 + 177147z`: buyer `41768185618 + 104485552128z`. -/
def route10r70814 : Chain :=
  ⟨⟨41768185618, 104485552128⟩, 16,
    [⟨⟨35241906610, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨30904500916, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5794593931, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨11589187762, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9281819026, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r70814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41768185618 104485552128 :=
  path (face J) hinv route10r70814 (by decide +kernel)

/-- Row (2,10), `t = 70866 + 177147z`: buyer `41798856466 + 104485552128z`. -/
def route10r70866 : Chain :=
  ⟨⟨41798856466, 104485552128⟩, 16,
    [⟨⟨35267785138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23195395828, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨30927194443, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r70866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41798856466 104485552128 :=
  path (face J) hinv route10r70866 (by decide +kernel)

/-- Row (2,10), `t = 71185 + 177147z`: buyer `41987010322 + 104485552128z`. -/
def route10r71185 : Chain :=
  ⟨⟨41987010322, 104485552128⟩, 16,
    [⟨⟨22116614491, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨31066410475, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r71185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41987010322 104485552128 :=
  path (face J) hinv route10r71185 (by decide +kernel)

/-- Row (2,10), `t = 71205 + 177147z`: buyer `41998806802 + 104485552128z`. -/
def route10r71205 : Chain :=
  ⟨⟨41998806802, 104485552128⟩, 16,
    [⟨⟨35436493234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39329472475, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨31075138738, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7374276091, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r71205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41998806802 104485552128 :=
  path (face J) hinv route10r71205 (by decide +kernel)

/-- Row (2,10), `t = 71246 + 177147z`: buyer `42022989586 + 104485552128z`. -/
def route10r71246 : Chain :=
  ⟨⟨42022989586, 104485552128⟩, 16,
    [⟨⟨15546515860, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨485828596, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨9338442130, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r71246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42022989586 104485552128 :=
  path (face J) hinv route10r71246 (by decide +kernel)

/-- Row (2,10), `t = 71300 + 177147z`: buyer `42054840082 + 104485552128z`. -/
def route10r71300 : Chain :=
  ⟨⟨42054840082, 104485552128⟩, 16,
    [⟨⟨35483771314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨31116598066, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4153564459, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨16614257842, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨9345520018, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r71300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42054840082 104485552128 :=
  path (face J) hinv route10r71300 (by decide +kernel)

/-- Row (2,10), `t = 71344 + 177147z`: buyer `42080792338 + 104485552128z`. -/
def route10r71344 : Chain :=
  ⟨⟨42080792338, 104485552128⟩, 16,
    [⟨⟨15567900139, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4378471867, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨11083007035, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r71344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42080792338 104485552128 :=
  path (face J) hinv route10r71344 (by decide +kernel)

/-- Row (2,10), `t = 71519 + 177147z`: buyer `42184011538 + 104485552128z`. -/
def route10r71519 : Chain :=
  ⟨⟨42184011538, 104485552128⟩, 16,
    [⟨⟨20020927348, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨12498966379, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨17556847147, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨15606086356, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨29627179570, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r71519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42184011538 104485552128 :=
  path (face J) hinv route10r71519 (by decide +kernel)

/-- Row (2,10), `t = 71685 + 177147z`: buyer `42281922322 + 104485552128z`. -/
def route10r71685 : Chain :=
  ⟨⟨42281922322, 104485552128⟩, 16,
    [⟨⟨35675371954, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23463463060, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨31284617419, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r71685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42281922322 104485552128 :=
  path (face J) hinv route10r71685 (by decide +kernel)

/-- Row (2,10), `t = 71840 + 177147z`: buyer `42373345042 + 104485552128z`. -/
def route10r71840 : Chain :=
  ⟨⟨42373345042, 104485552128⟩, 16,
    [⟨⟨26453470699, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨1177037362, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨7838065396, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3919032667, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9416298898, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r71840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42373345042 104485552128 :=
  path (face J) hinv route10r71840 (by decide +kernel)

/-- Row (2,10), `t = 72119 + 177147z`: buyer `42537905938 + 104485552128z`. -/
def route10r72119 : Chain :=
  ⟨⟨42537905938, 104485552128⟩, 16,
    [⟨⟨35891358130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨31474021042, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39834307954, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1050318667, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨3934252603, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9452867986, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r72119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42537905938 104485552128 :=
  path (face J) hinv route10r72119 (by decide +kernel)

/-- Row (2,10), `t = 72129 + 177147z`: buyer `42543804178 + 104485552128z`. -/
def route10r72129 : Chain :=
  ⟨⟨42543804178, 104485552128⟩, 16,
    [⟨⟨16807428811, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨14939936722, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨15739192594, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r72129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42543804178 104485552128 :=
  path (face J) hinv route10r72129 (by decide +kernel)

/-- Row (2,10), `t = 72218 + 177147z`: buyer `42596298514 + 104485552128z`. -/
def route10r72218 : Chain :=
  ⟨⟨42596298514, 104485552128⟩, 16,
    [⟨⟨15758613010, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨17728439698, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨5909479858, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9465844114, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r72218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42596298514 104485552128 :=
  path (face J) hinv route10r72218 (by decide +kernel)

/-- Row (2,10), `t = 72277 + 177147z`: buyer `42631098130 + 104485552128z`. -/
def route10r72277 : Chain :=
  ⟨⟨42631098130, 104485552128⟩, 16,
    [⟨⟨31542974443, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r72277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42631098130 104485552128 :=
  path (face J) hinv route10r72277 (by decide +kernel)

/-- Row (2,10), `t = 72306 + 177147z`: buyer `42648203026 + 104485552128z`. -/
def route10r72306 : Chain :=
  ⟨⟨42648203026, 104485552128⟩, 16,
    [⟨⟨22464897067, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨21324101554, 52242776064⟩, false, 15, 15⟩,
     ⟨⟨17750042155, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨23666722930, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨15777815275, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7888907611, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r72306_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42648203026 104485552128 :=
  path (face J) hinv route10r72306 (by decide +kernel)

/-- Row (2,10), `t = 72317 + 177147z`: buyer `42654691090 + 104485552128z`. -/
def route10r72317 : Chain :=
  ⟨⟨42654691090, 104485552128⟩, 16,
    [⟨⟨31560430996, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15780214900, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨35505483796, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9478820242, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r72317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42654691090 104485552128 :=
  path (face J) hinv route10r72317 (by decide +kernel)

/-- Row (2,10), `t = 72393 + 177147z`: buyer `42699517714 + 104485552128z`. -/
def route10r72393 : Chain :=
  ⟨⟨42699517714, 104485552128⟩, 16,
    [⟨⟨8434472635, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨15796799227, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r72393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42699517714 104485552128 :=
  path (face J) hinv route10r72393 (by decide +kernel)

/-- Row (2,10), `t = 72619 + 177147z`: buyer `42832817938 + 104485552128z`. -/
def route10r72619 : Chain :=
  ⟨⟨42832817938, 104485552128⟩, 16,
    [⟨⟨31692227995, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15846113044, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11884585492, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨33843214171, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r72619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42832817938 104485552128 :=
  path (face J) hinv route10r72619 (by decide +kernel)

/-- Row (2,10), `t = 72666 + 177147z`: buyer `42860539666 + 104485552128z`. -/
def route10r72666 : Chain :=
  ⟨⟨42860539666, 104485552128⟩, 16,
    [⟨⟨22576745170, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨23784554260, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨352761643, 859963392⟩, false, 17, 17⟩,
     ⟨⟨4233139723, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨15856369723, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r72666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42860539666 104485552128 :=
  path (face J) hinv route10r72666 (by decide +kernel)

/-- Row (2,10), `t = 72987 + 177147z`: buyer `43049873170 + 104485552128z`. -/
def route10r72987 : Chain :=
  ⟨⟨43049873170, 104485552128⟩, 16,
    [⟨⟨36323330482, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5669119099, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨42040891, 102036672⟩, false, 6, 6⟩,
     ⟨⟨7963206868, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3981603538, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r72987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43049873170 104485552128 :=
  path (face J) hinv route10r72987 (by decide +kernel)

/-- Row (2,10), `t = 73001 + 177147z`: buyer `43058130706 + 104485552128z`. -/
def route10r73001 : Chain :=
  ⟨⟨43058130706, 104485552128⟩, 16,
    [⟨⟨36330297778, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨31858938091, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1196059186, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨4252654891, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨17010619570, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨9568473490, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r73001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43058130706 104485552128 :=
  path (face J) hinv route10r73001 (by decide +kernel)

/-- Row (2,10), `t = 73050 + 177147z`: buyer `43087032082 + 104485552128z`. -/
def route10r73050 : Chain :=
  ⟨⟨43087032082, 104485552128⟩, 16,
    [⟨⟨34044074731, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨8966340667, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨132984667, 322486272⟩, true, 14, 14⟩,
     ⟨⟨31880322379, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r73050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43087032082 104485552128 :=
  path (face J) hinv route10r73050 (by decide +kernel)

/-- Row (2,10), `t = 73096 + 177147z`: buyer `43114163986 + 104485552128z`. -/
def route10r73096 : Chain :=
  ⟨⟨43114163986, 104485552128⟩, 16,
    [⟨⟨36377575858, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8971986772, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨5981324500, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2523371275, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨31900397419, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r73096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43114163986 104485552128 :=
  path (face J) hinv route10r73096 (by decide +kernel)

/-- Row (2,10), `t = 73221 + 177147z`: buyer `43187891986 + 104485552128z`. -/
def route10r73221 : Chain :=
  ⟨⟨43187891986, 104485552128⟩, 16,
    [⟨⟨25592824882, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨3994368571, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6398206228, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨15977474578, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r73221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43187891986 104485552128 :=
  path (face J) hinv route10r73221 (by decide +kernel)

/-- Row (2,10), `t = 73366 + 177147z`: buyer `43273416466 + 104485552128z`. -/
def route10r73366 : Chain :=
  ⟨⟨43273416466, 104485552128⟩, 16,
    [⟨⟨20537969140, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨20261535643, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨4002278644, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18010253908, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r73366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43273416466 104485552128 :=
  path (face J) hinv route10r73366 (by decide +kernel)

/-- Row (2,10), `t = 73369 + 177147z`: buyer `43275185938 + 104485552128z`. -/
def route10r73369 : Chain :=
  ⟨⟨43275185938, 104485552128⟩, 16,
    [⟨⟨32019538411, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r73369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43275185938 104485552128 :=
  path (face J) hinv route10r73369 (by decide +kernel)

/-- Row (2,10), `t = 73455 + 177147z`: buyer `43325910802 + 104485552128z`. -/
def route10r73455 : Chain :=
  ⟨⟨43325910802, 104485552128⟩, 16,
    [⟨⟨34232818411, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨32057070004, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6010700626, 14495514624⟩, false, 29, 29⟩], 16⟩

theorem row10r73455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43325910802 104485552128 :=
  path (face J) hinv route10r73455 (by decide +kernel)

/-- Row (2,10), `t = 73620 + 177147z`: buyer `43423231762 + 104485552128z`. -/
def route10r73620 : Chain :=
  ⟨⟨43423231762, 104485552128⟩, 16,
    [⟨⟨36638351794, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20331682354, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨24096808594, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨714785707, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨22873142674, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨16064539147, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r73620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43423231762 104485552128 :=
  path (face J) hinv route10r73620 (by decide +kernel)

/-- Row (2,10), `t = 73758 + 177147z`: buyer `43504627474 + 104485552128z`. -/
def route10r73758 : Chain :=
  ⟨⟨43504627474, 104485552128⟩, 16,
    [⟨⟨36707029426, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨27159724747, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨16094651698, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨848741419, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨27159724756, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r73758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43504627474 104485552128 :=
  path (face J) hinv route10r73758 (by decide +kernel)

/-- Row (2,10), `t = 73856 + 177147z`: buyer `43562430226 + 104485552128z`. -/
def route10r73856 : Chain :=
  ⟨⟨43562430226, 104485552128⟩, 16,
    [⟨⟨16116035986, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨503626123, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨8058017908, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9680540050, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r73856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43562430226 104485552128 :=
  path (face J) hinv route10r73856 (by decide +kernel)

/-- Row (2,10), `t = 73944 + 177147z`: buyer `43614334738 + 104485552128z`. -/
def route10r73944 : Chain :=
  ⟨⟨43614334738, 104485552128⟩, 16,
    [⟨⟨34460708923, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨27228214450, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨8067619099, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r73944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43614334738 104485552128 :=
  path (face J) hinv route10r73944 (by decide +kernel)

/-- Row (2,10), `t = 73982 + 177147z`: buyer `43636748050 + 104485552128z`. -/
def route10r73982 : Chain :=
  ⟨⟨43636748050, 104485552128⟩, 16,
    [⟨⟨36818506162, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨16143530059, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨8071765003, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9697055122, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r73982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43636748050 104485552128 :=
  path (face J) hinv route10r73982 (by decide +kernel)

/-- Row (2,10), `t = 74031 + 177147z`: buyer `43665649426 + 104485552128z`. -/
def route10r74031 : Chain :=
  ⟨⟨43665649426, 104485552128⟩, 16,
    [⟨⟨25875940402, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨18173499787, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨638912116, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨16154222203, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r74031_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43665649426 104485552128 :=
  path (face J) hinv route10r74031 (by decide +kernel)

/-- Row (2,10), `t = 74320 + 177147z`: buyer `43836108562 + 104485552128z`. -/
def route10r74320 : Chain :=
  ⟨⟨43836108562, 104485552128⟩, 16,
    [⟨⟨36986716594, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32434568011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24325926004, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨1140277780, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨32434568020, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r74320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43836108562 104485552128 :=
  path (face J) hinv route10r74320 (by decide +kernel)

/-- Row (2,10), `t = 74324 + 177147z`: buyer `43838467858 + 104485552128z`. -/
def route10r74324 : Chain :=
  ⟨⟨43838467858, 104485552128⟩, 16,
    [⟨⟨8109078418, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3040904395, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨32436312724, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨240540283, 573308928⟩, true, 18, 18⟩,
     ⟨⟨9741881746, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r74324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43838467858 104485552128 :=
  path (face J) hinv route10r74324 (by decide +kernel)

/-- Row (2,10), `t = 74366 + 177147z`: buyer `43863240466 + 104485552128z`. -/
def route10r74366 : Chain :=
  ⟨⟨43863240466, 104485552128⟩, 16,
    [⟨⟨38989547083, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨4563934066, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨213934411, 509607936⟩, true, 21, 21⟩,
     ⟨⟨32454643060, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r74366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43863240466 104485552128 :=
  path (face J) hinv route10r74366 (by decide +kernel)

/-- Row (2,10), `t = 74504 + 177147z`: buyer `43944636178 + 104485552128z`. -/
def route10r74504 : Chain :=
  ⟨⟨43944636178, 104485552128⟩, 16,
    [⟨⟨32514868180, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨16257434068, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6096537748, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9765474706, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r74504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43944636178 104485552128 :=
  path (face J) hinv route10r74504 (by decide +kernel)

/-- Row (2,10), `t = 74508 + 177147z`: buyer `43946995474 + 104485552128z`. -/
def route10r74508 : Chain :=
  ⟨⟨43946995474, 104485552128⟩, 16,
    [⟨⟨34723551979, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨13021331986, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨2032288363, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨8129153458, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4572648820, 10871635968⟩, false, 27, 27⟩], 16⟩

theorem row10r74508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43946995474 104485552128 :=
  path (face J) hinv route10r74508 (by decide +kernel)

/-- Row (2,10), `t = 74577 + 177147z`: buyer `43987693330 + 104485552128z`. -/
def route10r74577 : Chain :=
  ⟨⟨43987693330, 104485552128⟩, 16,
    [⟨⟨16273363195, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r74577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43987693330 104485552128 :=
  path (face J) hinv route10r74577 (by decide +kernel)

/-- Row (2,10), `t = 74614 + 177147z`: buyer `44009516818 + 104485552128z`. -/
def route10r74614 : Chain :=
  ⟨⟨44009516818, 104485552128⟩, 16,
    [⟨⟨15454645138, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨20606193586, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨38202706, 90699264⟩, false, 9, 9⟩,
     ⟨⟨16281436852, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r74614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44009516818 104485552128 :=
  path (face J) hinv route10r74614 (by decide +kernel)

/-- Row (2,10), `t = 74666 + 177147z`: buyer `44040187666 + 104485552128z`. -/
def route10r74666 : Chain :=
  ⟨⟨44040187666, 104485552128⟩, 16,
    [⟨⟨16292783611, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9786708370, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r74666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44040187666 104485552128 :=
  path (face J) hinv route10r74666 (by decide +kernel)

/-- Row (2,10), `t = 74688 + 177147z`: buyer `44053163794 + 104485552128z`. -/
def route10r74688 : Chain :=
  ⟨⟨44053163794, 104485552128⟩, 16,
    [⟨⟨37169856946, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨5801239675, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨12223188082, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4248955, 10077696⟩, true, 9, 9⟩,
     ⟨⟨32595168331, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r74688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44053163794 104485552128 :=
  path (face J) hinv route10r74688 (by decide +kernel)

/-- Row (2,10), `t = 74763 + 177147z`: buyer `44097400594 + 104485552128z`. -/
def route10r74763 : Chain :=
  ⟨⟨44097400594, 104485552128⟩, 16,
    [⟨⟨15485506930, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8156974843, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r74763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44097400594 104485552128 :=
  path (face J) hinv route10r74763 (by decide +kernel)

/-- Row (2,10), `t = 74852 + 177147z`: buyer `44149894930 + 104485552128z`. -/
def route10r74852 : Chain :=
  ⟨⟨44149894930, 104485552128⟩, 16,
    [⟨⟨39244351051, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨5813977780, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨215332507, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1453494484, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨32666740210, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r74852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44149894930 104485552128 :=
  path (face J) hinv route10r74852 (by decide +kernel)

/-- Row (2,10), `t = 74909 + 177147z`: buyer `44183514898 + 104485552128z`. -/
def route10r74909 : Chain :=
  ⟨⟨44183514898, 104485552128⟩, 16,
    [⟨⟨20969910388, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨32691615796, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8172903700, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨574657291, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨9818558866, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r74909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44183514898 104485552128 :=
  path (face J) hinv route10r74909 (by decide +kernel)

/-- Row (2,10), `t = 74933 + 177147z`: buyer `44197670674 + 104485552128z`. -/
def route10r74933 : Chain :=
  ⟨⟨44197670674, 104485552128⟩, 16,
    [⟨⟨39286818379, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨1021940299, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨12263283604, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨6547803058, 15479341056⟩, true, 18, 18⟩,
     ⟨⟨23281077556, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r74933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44197670674 104485552128 :=
  path (face J) hinv route10r74933 (by decide +kernel)

/-- Row (2,10), `t = 75015 + 177147z`: buyer `44246036242 + 104485552128z`. -/
def route10r75015 : Chain :=
  ⟨⟨44246036242, 104485552128⟩, 16,
    [⟨⟨37332593074, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8184468916, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨31075405588, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨12276703378, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6905645650, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r75015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44246036242 104485552128 :=
  path (face J) hinv route10r75015 (by decide +kernel)

/-- Row (2,10), `t = 75132 + 177147z`: buyer `44315045650 + 104485552128z`. -/
def route10r75132 : Chain :=
  ⟨⟨44315045650, 104485552128⟩, 16,
    [⟨⟨16394468050, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨15561936532, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨182366443, 429981696⟩, true, 16, 16⟩,
     ⟨⟨18443776555, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r75132_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44315045650 104485552128 :=
  path (face J) hinv route10r75132 (by decide +kernel)

/-- Row (2,10), `t = 75139 + 177147z`: buyer `44319174418 + 104485552128z`. -/
def route10r75139 : Chain :=
  ⟨⟨44319174418, 104485552128⟩, 16,
    [⟨⟨37394303410, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10375590898, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨51295339, 120932352⟩, false, 11, 11⟩,
     ⟨⟨16395994900, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨32791990996, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r75139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44319174418 104485552128 :=
  path (face J) hinv route10r75139 (by decide +kernel)

/-- Row (2,10), `t = 75211 + 177147z`: buyer `44361641746 + 104485552128z`. -/
def route10r75211 : Chain :=
  ⟨⟨44361641746, 104485552128⟩, 16,
    [⟨⟨37430135218, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32823412786, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10385532955, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r75211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44361641746 104485552128 :=
  path (face J) hinv route10r75211 (by decide +kernel)

/-- Row (2,10), `t = 75224 + 177147z`: buyer `44369309458 + 104485552128z`. -/
def route10r75224 : Chain :=
  ⟨⟨44369309458, 104485552128⟩, 16,
    [⟨⟨37436604850, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6924885364, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1025908939, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨12310907275, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9859846546, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r75224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44369309458 104485552128 :=
  path (face J) hinv route10r75224 (by decide +kernel)

/-- Row (2,10), `t = 75257 + 177147z`: buyer `44388773650 + 104485552128z`. -/
def route10r75257 : Chain :=
  ⟨⟨44388773650, 104485552128⟩, 16,
    [⟨⟨32843487835, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r75257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44388773650 104485552128 :=
  path (face J) hinv route10r75257 (by decide +kernel)

/-- Row (2,10), `t = 75309 + 177147z`: buyer `44419444498 + 104485552128z`. -/
def route10r75309 : Chain :=
  ⟨⟨44419444498, 104485552128⟩, 16,
    [⟨⟨8774211259, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2599766299, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨8216545339, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r75309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44419444498 104485552128 :=
  path (face J) hinv route10r75309 (by decide +kernel)

/-- Row (2,10), `t = 75321 + 177147z`: buyer `44426522386 + 104485552128z`. -/
def route10r75321 : Chain :=
  ⟨⟨44426522386, 104485552128⟩, 16,
    [⟨⟨35102437435, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨8217854578, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2925203122, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8217854452, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨36980345611, 86973087744⟩, true, 30, 30⟩], 16⟩

theorem row10r75321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44426522386 104485552128 :=
  path (face J) hinv route10r75321 (by decide +kernel)

/-- Row (2,10), `t = 75449 + 177147z`: buyer `44502019858 + 104485552128z`. -/
def route10r75449 : Chain :=
  ⟨⟨44502019858, 104485552128⟩, 16,
    [⟨⟨21121075828, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨41673587860, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨8231819851, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13891196404, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨8231819698, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9889337746, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r75449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44502019858 104485552128 :=
  path (face J) hinv route10r75449 (by decide +kernel)

/-- Row (2,10), `t = 75485 + 177147z`: buyer `44523253522 + 104485552128z`. -/
def route10r75485 : Chain :=
  ⟨⟨44523253522, 104485552128⟩, 16,
    [⟨⟨16471495099, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9894056338, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r75485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44523253522 104485552128 :=
  path (face J) hinv route10r75485 (by decide +kernel)

/-- Row (2,10), `t = 75497 + 177147z`: buyer `44530331410 + 104485552128z`. -/
def route10r75497 : Chain :=
  ⟨⟨44530331410, 104485552128⟩, 16,
    [⟨⟨37572467122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨23456306251, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨16474113586, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨27800066674, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r75497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44530331410 104485552128 :=
  path (face J) hinv route10r75497 (by decide +kernel)

/-- Row (2,10), `t = 75616 + 177147z`: buyer `44600520466 + 104485552128z`. -/
def route10r75616 : Chain :=
  ⟨⟨44600520466, 104485552128⟩, 16,
    [⟨⟨37631689138, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33000160411, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35239917403, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r75616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44600520466 104485552128 :=
  path (face J) hinv route10r75616 (by decide +kernel)

/-- Row (2,10), `t = 75685 + 177147z`: buyer `44641218322 + 104485552128z`. -/
def route10r75685 : Chain :=
  ⟨⟨44641218322, 104485552128⟩, 16,
    [⟨⟨41803939243, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨979779826, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨33030272980, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r75685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44641218322 104485552128 :=
  path (face J) hinv route10r75685 (by decide +kernel)

/-- Row (2,10), `t = 75780 + 177147z`: buyer `44697251602 + 104485552128z`. -/
def route10r75780 : Chain :=
  ⟨⟨44697251602, 104485552128⟩, 16,
    [⟨⟨31392308395, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨27904274290, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨33071732299, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r75780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44697251602 104485552128 :=
  path (face J) hinv route10r75780 (by decide +kernel)

/-- Row (2,10), `t = 75803 + 177147z`: buyer `44710817554 + 104485552128z`. -/
def route10r75803 : Chain :=
  ⟨⟨44710817554, 104485552128⟩, 16,
    [⟨⟨33081769819, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r75803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44710817554 104485552128 :=
  path (face J) hinv route10r75803 (by decide +kernel)

/-- Row (2,10), `t = 75804 + 177147z`: buyer `44711407378 + 104485552128z`. -/
def route10r75804 : Chain :=
  ⟨⟨44711407378, 104485552128⟩, 16,
    [⟨⟨35327531755, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨2616854203, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨8270551540, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1163046322, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨16541103115, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r75804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44711407378 104485552128 :=
  path (face J) hinv route10r75804 (by decide +kernel)

/-- Row (2,10), `t = 75958 + 177147z`: buyer `44802240274 + 104485552128z`. -/
def route10r75958 : Chain :=
  ⟨⟨44802240274, 104485552128⟩, 16,
    [⟨⟨37801890226, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33149413963, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2949941755, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨33149413972, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r75958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44802240274 104485552128 :=
  path (face J) hinv route10r75958 (by decide +kernel)

/-- Row (2,10), `t = 75962 + 177147z`: buyer `44804599570 + 104485552128z`. -/
def route10r75962 : Chain :=
  ⟨⟨44804599570, 104485552128⟩, 16,
    [⟨⟨8287789906, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3733716628, 8707129344⟩, false, 14, 14⟩,
     ⟨⟨5244617044, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨16575579604, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9956577682, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r75962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44804599570 104485552128 :=
  path (face J) hinv route10r75962 (by decide +kernel)

/-- Row (2,10), `t = 75976 + 177147z`: buyer `44812857106 + 104485552128z`. -/
def route10r75976 : Chain :=
  ⟨⟨44812857106, 104485552128⟩, 16,
    [⟨⟨21268602100, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨16578634708, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13988222740, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨20982334555, 48922361856⟩, true, 26, 26⟩], 16⟩

theorem row10r75976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44812857106 104485552128 :=
  path (face J) hinv route10r75976 (by decide +kernel)

/-- Row (2,10), `t = 76030 + 177147z`: buyer `44844707602 + 104485552128z`. -/
def route10r76030 : Chain :=
  ⟨⟨44844707602, 104485552128⟩, 16,
    [⟨⟨21283718644, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨11810951794, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20997247636, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨33180835771, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r76030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44844707602 104485552128 :=
  path (face J) hinv route10r76030 (by decide +kernel)

/-- Row (2,10), `t = 76128 + 177147z`: buyer `44902510354 + 104485552128z`. -/
def route10r76128 : Chain :=
  ⟨⟨44902510354, 104485552128⟩, 16,
    [⟨⟨35478526699, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨3504052018, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨33223604491, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18688277323, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8305901083, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r76128_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44902510354 104485552128 :=
  path (face J) hinv route10r76128 (by decide +kernel)

/-- Row (2,10), `t = 76214 + 177147z`: buyer `44953235218 + 104485552128z`. -/
def route10r76214 : Chain :=
  ⟨⟨44953235218, 104485552128⟩, 16,
    [⟨⟨21335226868, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨33261135922, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9989607826, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r76214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44953235218 104485552128 :=
  path (face J) hinv route10r76214 (by decide +kernel)

/-- Row (2,10), `t = 76215 + 177147z`: buyer `44953825042 + 104485552128z`. -/
def route10r76215 : Chain :=
  ⟨⟨44953825042, 104485552128⟩, 16,
    [⟨⟨31572508123, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨43900219, 102036672⟩, false, 6, 6⟩,
     ⟨⟨12473089426, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨16630786162, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨16630786171, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r76215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44953825042 104485552128 :=
  path (face J) hinv route10r76215 (by decide +kernel)

/-- Row (2,10), `t = 76304 + 177147z`: buyer `45006319378 + 104485552128z`. -/
def route10r76304 : Chain :=
  ⟨⟨45006319378, 104485552128⟩, 16,
    [⟨⟨16650206587, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10001404306, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r76304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45006319378 104485552128 :=
  path (face J) hinv route10r76304 (by decide +kernel)

/-- Row (2,10), `t = 76349 + 177147z`: buyer `45032861458 + 104485552128z`. -/
def route10r76349 : Chain :=
  ⟨⟨45032861458, 104485552128⟩, 16,
    [⟨⟨33320051803, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10007302546, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r76349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45032861458 104485552128 :=
  path (face J) hinv route10r76349 (by decide +kernel)

/-- Row (2,10), `t = 76619 + 177147z`: buyer `45192113938 + 104485552128z`. -/
def route10r76619 : Chain :=
  ⟨⟨45192113938, 104485552128⟩, 16,
    [⟨⟨21448600948, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨33437883547, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18808809499, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10042691986, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r76619_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45192113938 104485552128 :=
  path (face J) hinv route10r76619 (by decide +kernel)

/-- Row (2,10), `t = 76947 + 177147z`: buyer `45385576210 + 104485552128z`. -/
def route10r76947 : Chain :=
  ⟨⟨45385576210, 104485552128⟩, 16,
    [⟨⟨26895156274, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨33581026891, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨6723789076, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨8395256827, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r76947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45385576210 104485552128 :=
  path (face J) hinv route10r76947 (by decide +kernel)

/-- Row (2,10), `t = 77050 + 177147z`: buyer `45446328082 + 104485552128z`. -/
def route10r77050 : Chain :=
  ⟨⟨45446328082, 104485552128⟩, 16,
    [⟨⟨38345339314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33625977931, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨591081643, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨16812989362, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨33625977940, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r77050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45446328082 104485552128 :=
  path (face J) hinv route10r77050 (by decide +kernel)

/-- Row (2,10), `t = 77076 + 177147z`: buyer `45461663506 + 104485552128z`. -/
def route10r77076 : Chain :=
  ⟨⟨45461663506, 104485552128⟩, 16,
    [⟨⟨21286119538, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨18920995147, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨14190746356, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨33637324699, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r77076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45461663506 104485552128 :=
  path (face J) hinv route10r77076 (by decide +kernel)

/-- Row (2,10), `t = 77122 + 177147z`: buyer `45488795410 + 104485552128z`. -/
def route10r77122 : Chain :=
  ⟨⟨45488795410, 104485552128⟩, 16,
    [⟨⟨38381171122, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18932287348, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨13162267, 30233088⟩, false, 9, 9⟩,
     ⟨⟨33657399739, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r77122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45488795410 104485552128 :=
  path (face J) hinv route10r77122 (by decide +kernel)

/-- Row (2,10), `t = 77142 + 177147z`: buyer `45500591890 + 104485552128z`. -/
def route10r77142 : Chain :=
  ⟨⟨45500591890, 104485552128⟩, 16,
    [⟨⟨33666128020, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14202897778, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨18937197010, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r77142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45500591890 104485552128 :=
  path (face J) hinv route10r77142 (by decide +kernel)

/-- Row (2,10), `t = 77211 + 177147z`: buyer `45541289746 + 104485552128z`. -/
def route10r77211 : Chain :=
  ⟨⟨45541289746, 104485552128⟩, 16,
    [⟨⟨28431202987, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨33696240571, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r77211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45541289746 104485552128 :=
  path (face J) hinv route10r77211 (by decide +kernel)

/-- Row (2,10), `t = 77261 + 177147z`: buyer `45570780946 + 104485552128z`. -/
def route10r77261 : Chain :=
  ⟨⟨45570780946, 104485552128⟩, 16,
    [⟨⟨14224807099, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨16859030635, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r77261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45570780946 104485552128 :=
  path (face J) hinv route10r77261 (by decide +kernel)

/-- Row (2,10), `t = 77326 + 177147z`: buyer `45609119506 + 104485552128z`. -/
def route10r77326 : Chain :=
  ⟨⟨45609119506, 104485552128⟩, 16,
    [⟨⟨38482694578, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10677580786, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨166837195, 382205952⟩, true, 19, 19⟩,
     ⟨⟨4218303538, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7118387218, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨33746428171, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r77326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45609119506 104485552128 :=
  path (face J) hinv route10r77326 (by decide +kernel)

/-- Row (2,10), `t = 77335 + 177147z`: buyer `45614427922 + 104485552128z`. -/
def route10r77335 : Chain :=
  ⟨⟨45614427922, 104485552128⟩, 16,
    [⟨⟨38487173554, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18984575188, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8437588948, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14238431371, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨21357647092, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r77335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45614427922 104485552128 :=
  path (face J) hinv route10r77335 (by decide +kernel)

/-- Row (2,10), `t = 77488 + 177147z`: buyer `45704670994 + 104485552128z`. -/
def route10r77488 : Chain :=
  ⟨⟨45704670994, 104485552128⟩, 16,
    [⟨⟨21691865332, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨12037444210, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨16908563611, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r77488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45704670994 104485552128 :=
  path (face J) hinv route10r77488 (by decide +kernel)

/-- Row (2,10), `t = 77550 + 177147z`: buyer `45741240082 + 104485552128z`. -/
def route10r77550 : Chain :=
  ⟨⟨45741240082, 104485552128⟩, 16,
    [⟨⟨38594171314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨33844184875, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨793223083, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨33844184884, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r77550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45741240082 104485552128 :=
  path (face J) hinv route10r77550 (by decide +kernel)

/-- Row (2,10), `t = 77622 + 177147z`: buyer `45783707410 + 104485552128z`. -/
def route10r77622 : Chain :=
  ⟨⟨45783707410, 104485552128⟩, 16,
    [⟨⟨27131085874, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨33875606683, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r77622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45783707410 104485552128 :=
  path (face J) hinv route10r77622 (by decide +kernel)

/-- Row (2,10), `t = 77636 + 177147z`: buyer `45791964946 + 104485552128z`. -/
def route10r77636 : Chain :=
  ⟨⟨45791964946, 104485552128⟩, 16,
    [⟨⟨21733295860, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨42881547412, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨251259067, 573308928⟩, true, 18, 18⟩,
     ⟨⟨8470429138, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4235214484, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10175992210, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r77636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45791964946 104485552128 :=
  path (face J) hinv route10r77636 (by decide +kernel)

/-- Row (2,10), `t = 77668 + 177147z`: buyer `45810839314 + 104485552128z`. -/
def route10r77668 : Chain :=
  ⟨⟨45810839314, 104485552128⟩, 16,
    [⟨⟨24130812475, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨33895681723, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r77668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45810839314 104485552128 :=
  path (face J) hinv route10r77668 (by decide +kernel)

/-- Row (2,10), `t = 77688 + 177147z`: buyer `45822635794 + 104485552128z`. -/
def route10r77688 : Chain :=
  ⟨⟨45822635794, 104485552128⟩, 16,
    [⟨⟨33904410004, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2383903828, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨10727567227, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r77688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45822635794 104485552128 :=
  path (face J) hinv route10r77688 (by decide +kernel)

/-- Row (2,10), `t = 78039 + 177147z`: buyer `46029664018 + 104485552128z`. -/
def route10r78039 : Chain :=
  ⟨⟨46029664018, 104485552128⟩, 16,
    [⟨⟨38837529010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6061519540, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨8514397819, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r78039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46029664018 104485552128 :=
  path (face J) hinv route10r78039 (by decide +kernel)

/-- Row (2,10), `t = 78212 + 177147z`: buyer `46131703570 + 104485552128z`. -/
def route10r78212 : Chain :=
  ⟨⟨46131703570, 104485552128⟩, 16,
    [⟨⟨38923624882, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17066545435, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1281436210, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨5399961643, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨10251489682, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r78212_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46131703570 104485552128 :=
  path (face J) hinv route10r78212 (by decide +kernel)

/-- Row (2,10), `t = 78401 + 177147z`: buyer `46243180306 + 104485552128z`. -/
def route10r78401 : Chain :=
  ⟨⟨46243180306, 104485552128⟩, 16,
    [⟨⟨8553893275, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10276262290, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r78401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46243180306 104485552128 :=
  path (face J) hinv route10r78401 (by decide +kernel)

/-- Row (2,10), `t = 78487 + 177147z`: buyer `46293905170 + 104485552128z`. -/
def route10r78487 : Chain :=
  ⟨⟨46293905170, 104485552128⟩, 16,
    [⟨⟨39060482482, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34253104690, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18288950194, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨12192633460, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r78487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46293905170 104485552128 :=
  path (face J) hinv route10r78487 (by decide +kernel)

/-- Row (2,10), `t = 78536 + 177147z`: buyer `46322806546 + 104485552128z`. -/
def route10r78536 : Chain :=
  ⟨⟨46322806546, 104485552128⟩, 16,
    [⟨⟨4284311122, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12852933355, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨19279400050, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨10293957010, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r78536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46322806546 104485552128 :=
  path (face J) hinv route10r78536 (by decide +kernel)

/-- Row (2,10), `t = 78659 + 177147z`: buyer `46395354898 + 104485552128z`. -/
def route10r78659 : Chain :=
  ⟨⟨46395354898, 104485552128⟩, 16,
    [⟨⟨41240315467, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨19309594546, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨8582041972, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r78659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46395354898 104485552128 :=
  path (face J) hinv route10r78659 (by decide +kernel)

/-- Row (2,10), `t = 78849 + 177147z`: buyer `46507421458 + 104485552128z`. -/
def route10r78849 : Chain :=
  ⟨⟨46507421458, 104485552128⟩, 16,
    [⟨⟨34411086523, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7258588372, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨34411086514, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨32663648539, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r78849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46507421458 104485552128 :=
  path (face J) hinv route10r78849 (by decide +kernel)

/-- Row (2,10), `t = 78869 + 177147z`: buyer `46519217938 + 104485552128z`. -/
def route10r78869 : Chain :=
  ⟨⟨46519217938, 104485552128⟩, 16,
    [⟨⟨39250590130, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34419814795, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1292200498, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨18377962642, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨10337603986, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r78869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46519217938 104485552128 :=
  path (face J) hinv route10r78869 (by decide +kernel)

/-- Row (2,10), `t = 78892 + 177147z`: buyer `46532783890 + 104485552128z`. -/
def route10r78892 : Chain :=
  ⟨⟨46532783890, 104485552128⟩, 16,
    [⟨⟨39262036402, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34429852315, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4595830507, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨19366791931, 43486543872⟩, true, 29, 29⟩], 16⟩

theorem row10r78892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46532783890 104485552128 :=
  path (face J) hinv route10r78892 (by decide +kernel)

/-- Row (2,10), `t = 79010 + 177147z`: buyer `46602383122 + 104485552128z`. -/
def route10r79010 : Chain :=
  ⟨⟨46602383122, 104485552128⟩, 16,
    [⟨⟨41424340555, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨43640457778, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨19395758962, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨34481349163, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r79010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46602383122 104485552128 :=
  path (face J) hinv route10r79010 (by decide +kernel)

/-- Row (2,10), `t = 79099 + 177147z`: buyer `46654877458 + 104485552128z`. -/
def route10r79099 : Chain :=
  ⟨⟨46654877458, 104485552128⟩, 16,
    [⟨⟨21844807732, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨34520189995, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1078755931, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨863979211, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨7281602578, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r79099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46654877458 104485552128 :=
  path (face J) hinv route10r79099 (by decide +kernel)

/-- Row (2,10), `t = 79126 + 177147z`: buyer `46670802706 + 104485552128z`. -/
def route10r79126 : Chain :=
  ⟨⟨46670802706, 104485552128⟩, 16,
    [⟨⟨17265986587, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r79126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46670802706 104485552128 :=
  path (face J) hinv route10r79126 (by decide +kernel)

/-- Row (2,10), `t = 79220 + 177147z`: buyer `46726246162 + 104485552128z`. -/
def route10r79220 : Chain :=
  ⟨⟨46726246162, 104485552128⟩, 16,
    [⟨⟨8643249019, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨10383610258, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r79220_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46726246162 104485552128 :=
  path (face J) hinv route10r79220 (by decide +kernel)

/-- Row (2,10), `t = 79260 + 177147z`: buyer `46749839122 + 104485552128z`. -/
def route10r79260 : Chain :=
  ⟨⟨46749839122, 104485552128⟩, 16,
    [⟨⟨39445176754, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34590452626, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4323806587, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨34590452635, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r79260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46749839122 104485552128 :=
  path (face J) hinv route10r79260 (by decide +kernel)

/-- Row (2,10), `t = 79342 + 177147z`: buyer `46798204690 + 104485552128z`. -/
def route10r79342 : Chain :=
  ⟨⟨46798204690, 104485552128⟩, 16,
    [⟨⟨29215888795, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨16433937172, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8656559659, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3651986098, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨36976359259, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r79342_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46798204690 104485552128 :=
  path (face J) hinv route10r79342 (by decide +kernel)

/-- Row (2,10), `t = 79706 + 177147z`: buyer `47012900626 + 104485552128z`. -/
def route10r79706 : Chain :=
  ⟨⟨47012900626, 104485552128⟩, 16,
    [⟨⟨39667134898, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨17392546612, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨271758475, 603979776⟩, true, 26, 26⟩,
     ⟨⟨3668740210, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨10447311250, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r79706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47012900626 104485552128 :=
  path (face J) hinv route10r79706 (by decide +kernel)

/-- Row (2,10), `t = 79875 + 177147z`: buyer `47112580882 + 104485552128z`. -/
def route10r79875 : Chain :=
  ⟨⟨47112580882, 104485552128⟩, 16,
    [⟨⟨29412152308, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨34858847179, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11029557115, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r79875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47112580882 104485552128 :=
  path (face J) hinv route10r79875 (by decide +kernel)

/-- Row (2,10), `t = 79912 + 177147z`: buyer `47134404370 + 104485552128z`. -/
def route10r79912 : Chain :=
  ⟨⟨47134404370, 104485552128⟩, 16,
    [⟨⟨39769653682, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34874994484, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨817382683, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨9808592203, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨11034666226, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r79912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47134404370 104485552128 :=
  path (face J) hinv route10r79912 (by decide +kernel)

/-- Row (2,10), `t = 79929 + 177147z`: buyer `47144431378 + 104485552128z`. -/
def route10r79929 : Chain :=
  ⟨⟨47144431378, 104485552128⟩, 16,
    [⟨⟨39778113970, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8720603380, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨39242715220, 86973087744⟩, false, 30, 30⟩], 16⟩

theorem row10r79929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47144431378 104485552128 :=
  path (face J) hinv route10r79929 (by decide +kernel)

/-- Row (2,10), `t = 79958 + 177147z`: buyer `47161536274 + 104485552128z`. -/
def route10r79958 : Chain :=
  ⟨⟨47161536274, 104485552128⟩, 16,
    [⟨⟨39792546226, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34895069524, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2180942164, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2453559508, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1840169620, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨10480341394, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r79958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47161536274 104485552128 :=
  path (face J) hinv route10r79958 (by decide +kernel)

/-- Row (2,10), `t = 79962 + 177147z`: buyer `47163895570 + 104485552128z`. -/
def route10r79962 : Chain :=
  ⟨⟨47163895570, 104485552128⟩, 16,
    [⟨⟨39794536882, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8724203794, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6210883378, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1552720843, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨39258917083, 86973087744⟩, true, 30, 30⟩], 16⟩

theorem row10r79962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47163895570 104485552128 :=
  path (face J) hinv route10r79962 (by decide +kernel)

/-- Row (2,10), `t = 79982 + 177147z`: buyer `47175692050 + 104485552128z`. -/
def route10r79982 : Chain :=
  ⟨⟨47175692050, 104485552128⟩, 16,
    [⟨⟨41933948491, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨2761083028, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨17452771732, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r79982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47175692050 104485552128 :=
  path (face J) hinv route10r79982 (by decide +kernel)

/-- Row (2,10), `t = 80007 + 177147z`: buyer `47190437650 + 104485552128z`. -/
def route10r80007 : Chain :=
  ⟨⟨47190437650, 104485552128⟩, 16,
    [⟨⟨9321567931, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨9820252594, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨34916453812, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r80007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47190437650 104485552128 :=
  path (face J) hinv route10r80007 (by decide +kernel)

/-- Row (2,10), `t = 80080 + 177147z`: buyer `47233494802 + 104485552128z`. -/
def route10r80080 : Chain :=
  ⟨⟨47233494802, 104485552128⟩, 16,
    [⟨⟨39853261234, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨39316851019, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨17474156011, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r80080_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47233494802 104485552128 :=
  path (face J) hinv route10r80080 (by decide +kernel)

/-- Row (2,10), `t = 80280 + 177147z`: buyer `47351459602 + 104485552128z`. -/
def route10r80280 : Chain :=
  ⟨⟨47351459602, 104485552128⟩, 16,
    [⟨⟨12471166315, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨33256443691, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨3117791602, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨35035594804, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r80280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47351459602 104485552128 :=
  path (face J) hinv route10r80280 (by decide +kernel)

/-- Row (2,10), `t = 80307 + 177147z`: buyer `47367384850 + 104485552128z`. -/
def route10r80307 : Chain :=
  ⟨⟨47367384850, 104485552128⟩, 16,
    [⟨⟨17523688987, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨44356837492, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨16633814059, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7392806290, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨33267628315, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r80307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47367384850 104485552128 :=
  path (face J) hinv route10r80307 (by decide +kernel)

/-- Row (2,10), `t = 80475 + 177147z`: buyer `47466475282 + 104485552128z`. -/
def route10r80475 : Chain :=
  ⟨⟨47466475282, 104485552128⟩, 16,
    [⟨⟨40049838514, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8780173876, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨463016980, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨14816543419, 32614907904⟩, false, 27, 27⟩], 16⟩

theorem row10r80475_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47466475282 104485552128 :=
  path (face J) hinv route10r80475 (by decide +kernel)

/-- Row (2,10), `t = 80543 + 177147z`: buyer `47506583314 + 104485552128z`. -/
def route10r80543 : Chain :=
  ⟨⟨47506583314, 104485552128⟩, 16,
    [⟨⟨40083679666, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2196898228, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3128005522, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨26362778059, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨26362778068, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10557018514, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r80543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47506583314 104485552128 :=
  path (face J) hinv route10r80543 (by decide +kernel)

/-- Row (2,10), `t = 80553 + 177147z`: buyer `47512481554 + 104485552128z`. -/
def route10r80553 : Chain :=
  ⟨⟨47512481554, 104485552128⟩, 16,
    [⟨⟨18770363083, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨13362885460, 29386561536⟩, false, 11, 11⟩,
     ⟨⟨26366051890, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6591512971, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨35154735796, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r80553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47512481554 104485552128 :=
  path (face J) hinv route10r80553 (by decide +kernel)

/-- Row (2,10), `t = 80595 + 177147z`: buyer `47537254162 + 104485552128z`. -/
def route10r80595 : Chain :=
  ⟨⟨47537254162, 104485552128⟩, 16,
    [⟨⟨16693466482, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨4396633147, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r80595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47537254162 104485552128 :=
  path (face J) hinv route10r80595 (by decide +kernel)

/-- Row (2,10), `t = 80801 + 177147z`: buyer `47658757906 + 104485552128z`. -/
def route10r80801 : Chain :=
  ⟨⟨47658757906, 104485552128⟩, 16,
    [⟨⟨42363340363, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨9917709076, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1652947732, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨275492692, 603979776⟩, true, 26, 26⟩,
     ⟨⟨17631483220, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r80801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47658757906 104485552128 :=
  path (face J) hinv route10r80801 (by decide +kernel)

/-- Row (2,10), `t = 80944 + 177147z`: buyer `47743102738 + 104485552128z`. -/
def route10r80944 : Chain :=
  ⟨⟨47743102738, 104485552128⟩, 16,
    [⟨⟨35325373627, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨221032882, 483729408⟩, true, 13, 13⟩,
     ⟨⟨1397146123, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨5588584498, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨44708675995, 97844723712⟩, true, 27, 27⟩], 16⟩

theorem row10r80944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47743102738 104485552128 :=
  path (face J) hinv route10r80944 (by decide +kernel)

/-- Row (2,10), `t = 81079 + 177147z`: buyer `47822728978 + 104485552128z`. -/
def route10r81079 : Chain :=
  ⟨⟨47822728978, 104485552128⟩, 16,
    [⟨⟨22697115508, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨14927747131, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨18892929970, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨35384289499, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r81079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47822728978 104485552128 :=
  path (face J) hinv route10r81079 (by decide +kernel)

/-- Row (2,10), `t = 81307 + 177147z`: buyer `47957208850 + 104485552128z`. -/
def route10r81307 : Chain :=
  ⟨⟨47957208850, 104485552128⟩, 16,
    [⟨⟨17741895931, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2105117515, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨12630705211, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r81307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 47957208850 104485552128 :=
  path (face J) hinv route10r81307 (by decide +kernel)

/-- Row (2,10), `t = 81444 + 177147z`: buyer `48038014738 + 104485552128z`. -/
def route10r81444 : Chain :=
  ⟨⟨48038014738, 104485552128⟩, 16,
    [⟨⟨18977981131, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨35543580571, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r81444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48038014738 104485552128 :=
  path (face J) hinv route10r81444 (by decide +kernel)

/-- Row (2,10), `t = 81461 + 177147z`: buyer `48048041746 + 104485552128z`. -/
def route10r81461 : Chain :=
  ⟨⟨48048041746, 104485552128⟩, 16,
    [⟨⟨35550999604, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3749519476, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨10677342610, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r81461_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48048041746 104485552128 :=
  path (face J) hinv route10r81461 (by decide +kernel)

/-- Row (2,10), `t = 81550 + 177147z`: buyer `48100536082 + 104485552128z`. -/
def route10r81550 : Chain :=
  ⟨⟨48100536082, 104485552128⟩, 16,
    [⟨⟨40584827314, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨10146206827, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨35589840436, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨52133554, 113246208⟩, false, 22, 22⟩,
     ⟨⟨13917979, 30233088⟩, false, 9, 9⟩,
     ⟨⟨12668453947, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r81550_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48100536082 104485552128 :=
  path (face J) hinv route10r81550 (by decide +kernel)

/-- Row (2,10), `t = 81596 + 177147z`: buyer `48127667986 + 104485552128z`. -/
def route10r81596 : Chain :=
  ⟨⟨48127667986, 104485552128⟩, 16,
    [⟨⟨40607719858, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨8565690907, 18596183472⟩, false, 4, 4⟩,
     ⟨⟨35609915476, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8902478962, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5007644308, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨10695037330, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r81596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48127667986 104485552128 :=
  path (face J) hinv route10r81596 (by decide +kernel)

/-- Row (2,10), `t = 82036 + 177147z`: buyer `48387190546 + 104485552128z`. -/
def route10r82036 : Chain :=
  ⟨⟨48387190546, 104485552128⟩, 16,
    [⟨⟨35801937595, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3185987851, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨15103942354, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨12743951419, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r82036_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48387190546 104485552128 :=
  path (face J) hinv route10r82036 (by decide +kernel)

/-- Row (2,10), `t = 82099 + 177147z`: buyer `48424349458 + 104485552128z`. -/
def route10r82099 : Chain :=
  ⟨⟨48424349458, 104485552128⟩, 16,
    [⟨⟨40858044850, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨35829431659, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨38261214388, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨11336656114, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r82099_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48424349458 104485552128 :=
  path (face J) hinv route10r82099 (by decide +kernel)

/-- Row (2,10), `t = 82125 + 177147z`: buyer `48439684882 + 104485552128z`. -/
def route10r82125 : Chain :=
  ⟨⟨48439684882, 104485552128⟩, 16,
    [⟨⟨17010369451, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨35840778427, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r82125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48439684882 104485552128 :=
  path (face J) hinv route10r82125 (by decide +kernel)

/-- Row (2,10), `t = 82140 + 177147z`: buyer `48448532242 + 104485552128z`. -/
def route10r82140 : Chain :=
  ⟨⟨48448532242, 104485552128⟩, 16,
    [⟨⟨40878449074, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨45369270235, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨40328240212, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨17923662100, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8506738171, 18345885696⟩, false, 23, 23⟩], 16⟩

theorem row10r82140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48448532242 104485552128 :=
  path (face J) hinv route10r82140 (by decide +kernel)

/-- Row (2,10), `t = 82381 + 177147z`: buyer `48590679826 + 104485552128z`. -/
def route10r82381 : Chain :=
  ⟨⟨48590679826, 104485552128⟩, 16,
    [⟨⟨40998386098, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨34126787467, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨20223281458, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4494062539, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6741093835, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨20223281467, 43486543872⟩, false, 29, 29⟩], 16⟩

theorem row10r82381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48590679826 104485552128 :=
  path (face J) hinv route10r82381 (by decide +kernel)

/-- Row (2,10), `t = 82766 + 177147z`: buyer `48817762066 + 104485552128z`. -/
def route10r82766 : Chain :=
  ⟨⟨48817762066, 104485552128⟩, 16,
    [⟨⟨36120519730, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36120520171, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨2857189483, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨11428757938, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10848391570, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r82766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48817762066 104485552128 :=
  path (face J) hinv route10r82766 (by decide +kernel)

/-- Row (2,10), `t = 82847 + 177147z`: buyer `48865537810 + 104485552128z`. -/
def route10r82847 : Chain :=
  ⟨⟨48865537810, 104485552128⟩, 16,
    [⟨⟨41230297522, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨45759772018, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨8144256331, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨27116902036, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1129870891, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨10859008402, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r82847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48865537810 104485552128 :=
  path (face J) hinv route10r82847 (by decide +kernel)

/-- Row (2,10), `t = 82982 + 177147z`: buyer `48945164050 + 104485552128z`. -/
def route10r82982 : Chain :=
  ⟨⟨48945164050, 104485552128⟩, 16,
    [⟨⟨23229833716, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨18107392564, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18107392276, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨47798011, 102036672⟩, true, 6, 6⟩,
     ⟨⟨10876703122, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r82982_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 48945164050 104485552128 :=
  path (face J) hinv route10r82982 (by decide +kernel)

/-- Row (2,10), `t = 83079 + 177147z`: buyer `49002376978 + 104485552128z`. -/
def route10r83079 : Chain :=
  ⟨⟨49002376978, 104485552128⟩, 16,
    [⟨⟨23256987508, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨36257117275, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨30591942868, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨15295971403, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨30591942706, 65229815808⟩, false, 28, 28⟩], 16⟩

theorem row10r83079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49002376978 104485552128 :=
  path (face J) hinv route10r83079 (by decide +kernel)

/-- Row (2,10), `t = 83171 + 177147z`: buyer `49056640786 + 104485552128z`. -/
def route10r83171 : Chain :=
  ⟨⟨49056640786, 104485552128⟩, 16,
    [⟨⟨36297267355, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13611475252, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨22969364500, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨10901475730, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r83171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49056640786 104485552128 :=
  path (face J) hinv route10r83171 (by decide +kernel)

/-- Row (2,10), `t = 83378 + 177147z`: buyer `49178734354 + 104485552128z`. -/
def route10r83378 : Chain :=
  ⟨⟨49178734354, 104485552128⟩, 16,
    [⟨⟨36387605035, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1279251739, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨15351020875, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨10928607634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r83378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49178734354 104485552128 :=
  path (face J) hinv route10r83378 (by decide +kernel)

/-- Row (2,10), `t = 83494 + 177147z`: buyer `49247153938 + 104485552128z`. -/
def route10r83494 : Chain :=
  ⟨⟨49247153938, 104485552128⟩, 16,
    [⟨⟨18219114523, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12970443835, 27518828544⟩, false, 22, 22⟩], 16⟩

theorem row10r83494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49247153938 104485552128 :=
  path (face J) hinv route10r83494 (by decide +kernel)

/-- Row (2,10), `t = 83648 + 177147z`: buyer `49337986834 + 104485552128z`. -/
def route10r83648 : Chain :=
  ⟨⟨49337986834, 104485552128⟩, 16,
    [⟨⟨36505436788, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36505437076, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18252718219, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨10963997074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r83648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49337986834 104485552128 :=
  path (face J) hinv route10r83648 (by decide +kernel)

/-- Row (2,10), `t = 83681 + 177147z`: buyer `49357451026 + 104485552128z`. -/
def route10r83681 : Chain :=
  ⟨⟨49357451026, 104485552128⟩, 16,
    [⟨⟨43873289803, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨101558539, 214990848⟩, true, 15, 15⟩,
     ⟨⟨4564979794, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨27389878795, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨25998986548, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r83681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49357451026 104485552128 :=
  path (face J) hinv route10r83681 (by decide +kernel)

/-- Row (2,10), `t = 83871 + 177147z`: buyer `49469517586 + 104485552128z`. -/
def route10r83871 : Chain :=
  ⟨⟨49469517586, 104485552128⟩, 16,
    [⟨⟨41739905458, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨41178101707, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨18301378546, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4575344635, 9663676416⟩, false, 30, 30⟩], 16⟩

theorem row10r83871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49469517586 104485552128 :=
  path (face J) hinv route10r83871 (by decide +kernel)

/-- Row (2,10), `t = 83918 + 177147z`: buyer `49497239314 + 104485552128z`. -/
def route10r83918 : Chain :=
  ⟨⟨49497239314, 104485552128⟩, 16,
    [⟨⟨36623268532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13733725618, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨10999386514, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r83918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49497239314 104485552128 :=
  path (face J) hinv route10r83918 (by decide +kernel)

/-- Row (2,10), `t = 84197 + 177147z`: buyer `49661800210 + 104485552128z`. -/
def route10r84197 : Chain :=
  ⟨⟨49661800210, 104485552128⟩, 16,
    [⟨⟨36745028011, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11035955602, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r84197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49661800210 104485552128 :=
  path (face J) hinv route10r84197 (by decide +kernel)

/-- Row (2,10), `t = 84230 + 177147z`: buyer `49681264402 + 104485552128z`. -/
def route10r84230 : Chain :=
  ⟨⟨49681264402, 104485552128⟩, 16,
    [⟨⟨41918566834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨29440749268, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨18379714834, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r84230_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49681264402 104485552128 :=
  path (face J) hinv route10r84230 (by decide +kernel)

/-- Row (2,10), `t = 84240 + 177147z`: buyer `49687162642 + 104485552128z`. -/
def route10r84240 : Chain :=
  ⟨⟨49687162642, 104485552128⟩, 16,
    [⟨⟨17448441202, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨969357844, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2584954315, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨36763793803, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r84240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49687162642 104485552128 :=
  path (face J) hinv route10r84240 (by decide +kernel)

/-- Row (2,10), `t = 84350 + 177147z`: buyer `49752043282 + 104485552128z`. -/
def route10r84350 : Chain :=
  ⟨⟨49752043282, 104485552128⟩, 16,
    [⟨⟨18405899668, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1421812, 2985984⟩, false, 12, 12⟩,
     ⟨⟨818963668, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨11056009618, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r84350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 49752043282 104485552128 :=
  path (face J) hinv route10r84350 (by decide +kernel)

/-- Row (2,10), `t = 84773 + 177147z`: buyer `50001538834 + 104485552128z`. -/
def route10r84773 : Chain :=
  ⟨⟨50001538834, 104485552128⟩, 16,
    [⟨⟨23731199092, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨18498201202, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5852946475, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨11111453074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r84773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50001538834 104485552128 :=
  path (face J) hinv route10r84773 (by decide +kernel)

/-- Row (2,10), `t = 84815 + 177147z`: buyer `50026311442 + 104485552128z`. -/
def route10r84815 : Chain :=
  ⟨⟨50026311442, 104485552128⟩, 16,
    [⟨⟨44467832395, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨6587826868, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1156710331, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1646956756, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨37014731794, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r84815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50026311442 104485552128 :=
  path (face J) hinv route10r84815 (by decide +kernel)

/-- Row (2,10), `t = 84829 + 177147z`: buyer `50034568978 + 104485552128z`. -/
def route10r84829 : Chain :=
  ⟨⟨50034568978, 104485552128⟩, 16,
    [⟨⟨11713625659, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13882815595, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨9255210283, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5206055851, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨37020841588, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r84829_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50034568978 104485552128 :=
  path (face J) hinv route10r84829 (by decide +kernel)

/-- Row (2,10), `t = 84896 + 177147z`: buyer `50074087186 + 104485552128z`. -/
def route10r84896 : Chain :=
  ⟨⟨50074087186, 104485552128⟩, 16,
    [⟨⟨44510299723, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨9262520308, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26376473908, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r84896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50074087186 104485552128 :=
  path (face J) hinv route10r84896 (by decide +kernel)

/-- Row (2,10), `t = 84924 + 177147z`: buyer `50090602258 + 104485552128z`. -/
def route10r84924 : Chain :=
  ⟨⟨50090602258, 104485552128⟩, 16,
    [⟨⟨37062300907, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r84924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50090602258 104485552128 :=
  path (face J) hinv route10r84924 (by decide +kernel)

/-- Row (2,10), `t = 84953 + 177147z`: buyer `50107707154 + 104485552128z`. -/
def route10r84953 : Chain :=
  ⟨⟨50107707154, 104485552128⟩, 16,
    [⟨⟨37074956914, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9268739218, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1649636443, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨6598545778, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨11135046034, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r84953_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50107707154 104485552128 :=
  path (face J) hinv route10r84953 (by decide +kernel)

/-- Row (2,10), `t = 85169 + 177147z`: buyer `50235109138 + 104485552128z`. -/
def route10r85169 : Chain :=
  ⟨⟨50235109138, 104485552128⟩, 16,
    [⟨⟨18584611156, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨9292305547, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11163357586, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r85169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50235109138 104485552128 :=
  path (face J) hinv route10r85169 (by decide +kernel)

/-- Row (2,10), `t = 85197 + 177147z`: buyer `50251624210 + 104485552128z`. -/
def route10r85197 : Chain :=
  ⟨⟨50251624210, 104485552128⟩, 16,
    [⟨⟨42399807922, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨14889370132, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨37181441899, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r85197_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50251624210 104485552128 :=
  path (face J) hinv route10r85197 (by decide +kernel)

/-- Row (2,10), `t = 85583 + 177147z`: buyer `50479296274 + 104485552128z`. -/
def route10r85583 : Chain :=
  ⟨⟨50479296274, 104485552128⟩, 16,
    [⟨⟨18674948827, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1402202674, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨8863305787, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨31513976011, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨11217621394, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r85583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50479296274 104485552128 :=
  path (face J) hinv route10r85583 (by decide +kernel)

/-- Row (2,10), `t = 85588 + 177147z`: buyer `50482245394 + 104485552128z`. -/
def route10r85588 : Chain :=
  ⟨⟨50482245394, 104485552128⟩, 16,
    [⟨⟨23636862955, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9338019931, 19327352832⟩, true, 31, 31⟩], 16⟩

theorem row10r85588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50482245394 104485552128 :=
  path (face J) hinv route10r85588 (by decide +kernel)

/-- Row (2,10), `t = 85878 + 177147z`: buyer `50653294354 + 104485552128z`. -/
def route10r85878 : Chain :=
  ⟨⟨50653294354, 104485552128⟩, 16,
    [⟨⟨23716951723, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨10540867348, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨37478639755, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r85878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50653294354 104485552128 :=
  path (face J) hinv route10r85878 (by decide +kernel)

/-- Row (2,10), `t = 85914 + 177147z`: buyer `50674528018 + 104485552128z`. -/
def route10r85914 : Chain :=
  ⟨⟨50674528018, 104485552128⟩, 16,
    [⟨⟨26692755499, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1171698427, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1876834315, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨5272642900, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2343396916, 4831838208⟩, false, 29, 29⟩], 16⟩

theorem row10r85914_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50674528018 104485552128 :=
  path (face J) hinv route10r85914 (by decide +kernel)

/-- Row (2,10), `t = 85993 + 177147z`: buyer `50721124114 + 104485552128z`. -/
def route10r85993 : Chain :=
  ⟨⟨50721124114, 104485552128⟩, 16,
    [⟨⟨42795948466, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨2968588882, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨37528827355, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r85993_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50721124114 104485552128 :=
  path (face J) hinv route10r85993 (by decide +kernel)

/-- Row (2,10), `t = 86134 + 177147z`: buyer `50804289298 + 104485552128z`. -/
def route10r86134 : Chain :=
  ⟨⟨50804289298, 104485552128⟩, 16,
    [⟨⟨24112191988, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨26761107115, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨9397590427, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨11893825387, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨37590361714, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r86134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50804289298 104485552128 :=
  path (face J) hinv route10r86134 (by decide +kernel)

/-- Row (2,10), `t = 86148 + 177147z`: buyer `50812546834 + 104485552128z`. -/
def route10r86148 : Chain :=
  ⟨⟨50812546834, 104485552128⟩, 16,
    [⟨⟨42873086386, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37596471499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14098676500, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨14098677940, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨37596471508, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r86148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50812546834 104485552128 :=
  path (face J) hinv route10r86148 (by decide +kernel)

/-- Row (2,10), `t = 86169 + 177147z`: buyer `50824933138 + 104485552128z`. -/
def route10r86169 : Chain :=
  ⟨⟨50824933138, 104485552128⟩, 16,
    [⟨⟨42883537330, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨15059239444, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨11898658324, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨18802817812, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18802818100, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r86169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50824933138 104485552128 :=
  path (face J) hinv route10r86169 (by decide +kernel)

/-- Row (2,10), `t = 86319 + 177147z`: buyer `50913406738 + 104485552128z`. -/
def route10r86319 : Chain :=
  ⟨⟨50913406738, 104485552128⟩, 16,
    [⟨⟨42958186930, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨18835549138, 38654705664⟩, true, 32, 32⟩], 16⟩

theorem row10r86319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50913406738 104485552128 :=
  path (face J) hinv route10r86319 (by decide +kernel)

/-- Row (2,10), `t = 86375 + 177147z`: buyer `50946436882 + 104485552128z`. -/
def route10r86375 : Chain :=
  ⟨⟨50946436882, 104485552128⟩, 16,
    [⟨⟨42986056114, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37695537451, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨26835983218, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨11321430418, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r86375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50946436882 104485552128 :=
  path (face J) hinv route10r86375 (by decide +kernel)

/-- Row (2,10), `t = 86436 + 177147z`: buyer `50982416146 + 104485552128z`. -/
def route10r86436 : Chain :=
  ⟨⟨50982416146, 104485552128⟩, 16,
    [⟨⟨31828071412, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨5035300363, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨18861079339, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨35806580146, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨11935526779, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r86436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 50982416146 104485552128 :=
  path (face J) hinv route10r86436 (by decide +kernel)

/-- Row (2,10), `t = 86467 + 177147z`: buyer `51000700690 + 104485552128z`. -/
def route10r86467 : Chain :=
  ⟨⟨51000700690, 104485552128⟩, 16,
    [⟨⟨43031841202, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨37735687531, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37735687540, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r86467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51000700690 104485552128 :=
  path (face J) hinv route10r86467 (by decide +kernel)

/-- Row (2,10), `t = 86499 + 177147z`: buyer `51019575058 + 104485552128z`. -/
def route10r86499 : Chain :=
  ⟨⟨51019575058, 104485552128⟩, 16,
    [⟨⟨40311763003, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10617089842, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨9437413195, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r86499_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51019575058 104485552128 :=
  path (face J) hinv route10r86499 (by decide +kernel)

/-- Row (2,10), `t = 86580 + 177147z`: buyer `51067350802 + 104485552128z`. -/
def route10r86580 : Chain :=
  ⟨⟨51067350802, 104485552128⟩, 16,
    [⟨⟨40349511739, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨18892501147, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2361562642, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨21254063563, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10627031899, 21743271936⟩, false, 28, 28⟩], 16⟩

theorem row10r86580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51067350802 104485552128 :=
  path (face J) hinv route10r86580 (by decide +kernel)

/-- Row (2,10), `t = 86595 + 177147z`: buyer `51076198162 + 104485552128z`. -/
def route10r86595 : Chain :=
  ⟨⟨51076198162, 104485552128⟩, 16,
    [⟨⟨43095542194, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨7971654763, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨31886619058, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨18895774258, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r86595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51076198162 104485552128 :=
  path (face J) hinv route10r86595 (by decide +kernel)

/-- Row (2,10), `t = 86678 + 177147z`: buyer `51125153554 + 104485552128z`. -/
def route10r86678 : Chain :=
  ⟨⟨51125153554, 104485552128⟩, 16,
    [⟨⟨45444580939, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨18913885435, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r86678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51125153554 104485552128 :=
  path (face J) hinv route10r86678 (by decide +kernel)

/-- Row (2,10), `t = 86694 + 177147z`: buyer `51134590738 + 104485552128z`. -/
def route10r86694 : Chain :=
  ⟨⟨51134590738, 104485552128⟩, 16,
    [⟨⟨30301979698, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2364672052, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨37834753492, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r86694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51134590738 104485552128 :=
  path (face J) hinv route10r86694 (by decide +kernel)

/-- Row (2,10), `t = 86740 + 177147z`: buyer `51161722642 + 104485552128z`. -/
def route10r86740 : Chain :=
  ⟨⟨51161722642, 104485552128⟩, 16,
    [⟨⟨37854828532, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18927414235, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨599551435, 1224440064⟩, false, 8, 8⟩,
     ⟨⟨5988752146, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨14195560699, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r86740_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51161722642 104485552128 :=
  path (face J) hinv route10r86740 (by decide +kernel)

/-- Row (2,10), `t = 87039 + 177147z`: buyer `51338080018 + 104485552128z`. -/
def route10r87039 : Chain :=
  ⟨⟨51338080018, 104485552128⟩, 16,
    [⟨⟨43316505010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4006263826, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨14244493618, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨37985316283, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r87039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51338080018 104485552128 :=
  path (face J) hinv route10r87039 (by decide +kernel)

/-- Row (2,10), `t = 87286 + 177147z`: buyer `51483766546 + 104485552128z`. -/
def route10r87286 : Chain :=
  ⟨⟨51483766546, 104485552128⟩, 16,
    [⟨⟨38093110516, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2678421835, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨223201819, 452984832⟩, false, 24, 24⟩,
     ⟨⟨24105796498, 48922361856⟩, false, 26, 26⟩], 16⟩

theorem row10r87286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51483766546 104485552128 :=
  path (face J) hinv route10r87286 (by decide +kernel)

/-- Row (2,10), `t = 87289 + 177147z`: buyer `51485536018 + 104485552128z`. -/
def route10r87289 : Chain :=
  ⟨⟨51485536018, 104485552128⟩, 16,
    [⟨⟨43440921010, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨4519992187, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4761802450, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨28570814740, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨38094419755, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r87289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51485536018 104485552128 :=
  path (face J) hinv route10r87289 (by decide +kernel)

/-- Row (2,10), `t = 87414 + 177147z`: buyer `51559264018 + 104485552128z`. -/
def route10r87414 : Chain :=
  ⟨⟨51559264018, 104485552128⟩, 16,
    [⟨⟨12070573012, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨19074485746, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r87414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51559264018 104485552128 :=
  path (face J) hinv route10r87414 (by decide +kernel)

/-- Row (2,10), `t = 87451 + 177147z`: buyer `51581087506 + 104485552128z`. -/
def route10r87451 : Chain :=
  ⟨⟨51581087506, 104485552128⟩, 16,
    [⟨⟨24480867700, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨13585142386, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨12075682123, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨19082559403, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r87451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51581087506 104485552128 :=
  path (face J) hinv route10r87451 (by decide +kernel)

/-- Row (2,10), `t = 87516 + 177147z`: buyer `51619426066 + 104485552128z`. -/
def route10r87516 : Chain :=
  ⟨⟨51619426066, 104485552128⟩, 16,
    [⟨⟨43553890738, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨6797619892, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨38193485707, 77309411328⟩, true, 33, 33⟩], 16⟩

theorem row10r87516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51619426066 104485552128 :=
  path (face J) hinv route10r87516 (by decide +kernel)

/-- Row (2,10), `t = 87536 + 177147z`: buyer `51631222546 + 104485552128z`. -/
def route10r87536 : Chain :=
  ⟨⟨51631222546, 104485552128⟩, 16,
    [⟨⟨43563844018, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38202213979, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1434200626, 2902376448⟩, false, 14, 14⟩,
     ⟨⟨20397520018, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨11473605010, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r87536_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51631222546 104485552128 :=
  path (face J) hinv route10r87536 (by decide +kernel)

/-- Row (2,10), `t = 87743 + 177147z`: buyer `51753316114 + 104485552128z`. -/
def route10r87743 : Chain :=
  ⟨⟨51753316114, 104485552128⟩, 16,
    [⟨⟨38292551659, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11500736914, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r87743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51753316114 104485552128 :=
  path (face J) hinv route10r87743 (by decide +kernel)

/-- Row (2,10), `t = 87812 + 177147z`: buyer `51794013970 + 104485552128z`. -/
def route10r87812 : Chain :=
  ⟨⟨51794013970, 104485552128⟩, 16,
    [⟨⟨46039123531, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨4790333035, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨719361307, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨16167374011, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨27282443572, 55037657088⟩, false, 23, 23⟩], 16⟩

theorem row10r87812_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51794013970 104485552128 :=
  path (face J) hinv route10r87812 (by decide +kernel)

/-- Row (2,10), `t = 87878 + 177147z`: buyer `51832942354 + 104485552128z`. -/
def route10r87878 : Chain :=
  ⟨⟨51832942354, 104485552128⟩, 16,
    [⟨⟨24600400372, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨38351467531, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19175733748, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4044881323, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨11518431634, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r87878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51832942354 104485552128 :=
  path (face J) hinv route10r87878 (by decide +kernel)

/-- Row (2,10), `t = 88059 + 177147z`: buyer `51939700498 + 104485552128z`. -/
def route10r88059 : Chain :=
  ⟨⟨51939700498, 104485552128⟩, 16,
    [⟨⟨24319274491, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨19215229330, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨38430458452, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r88059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51939700498 104485552128 :=
  path (face J) hinv route10r88059 (by decide +kernel)

/-- Row (2,10), `t = 88137 + 177147z`: buyer `51985706770 + 104485552128z`. -/
def route10r88137 : Chain :=
  ⟨⟨51985706770, 104485552128⟩, 16,
    [⟨⟨38464498738, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨8113605202, 16307453952⟩, false, 26, 26⟩], 16⟩

theorem row10r88137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51985706770 104485552128 :=
  path (face J) hinv route10r88137 (by decide +kernel)

/-- Row (2,10), `t = 88148 + 177147z`: buyer `51992194834 + 104485552128z`. -/
def route10r88148 : Chain :=
  ⟨⟨51992194834, 104485552128⟩, 16,
    [⟨⟨38469299284, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37567675, 75497472⟩, false, 23, 23⟩,
     ⟨⟨7212993652, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨11553821074, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r88148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51992194834 104485552128 :=
  path (face J) hinv route10r88148 (by decide +kernel)

/-- Row (2,10), `t = 88224 + 177147z`: buyer `52037021458 + 104485552128z`. -/
def route10r88224 : Chain :=
  ⟨⟨52037021458, 104485552128⟩, 16,
    [⟨⟨19251233371, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r88224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52037021458 104485552128 :=
  path (face J) hinv route10r88224 (by decide +kernel)

/-- Row (2,10), `t = 88261 + 177147z`: buyer `52058844946 + 104485552128z`. -/
def route10r88261 : Chain :=
  ⟨⟨52058844946, 104485552128⟩, 16,
    [⟨⟨43924650418, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨12187530226, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨42317812, 84934656⟩, true, 20, 20⟩,
     ⟨⟨19259307028, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r88261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52058844946 104485552128 :=
  path (face J) hinv route10r88261 (by decide +kernel)

/-- Row (2,10), `t = 88283 + 177147z`: buyer `52071821074 + 104485552128z`. -/
def route10r88283 : Chain :=
  ⟨⟨52071821074, 104485552128⟩, 16,
    [⟨⟨43935599026, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38528215156, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14448080404, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨11571515794, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r88283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52071821074 104485552128 :=
  path (face J) hinv route10r88283 (by decide +kernel)

/-- Row (2,10), `t = 88286 + 177147z`: buyer `52073590546 + 104485552128z`. -/
def route10r88286 : Chain :=
  ⟨⟨52073590546, 104485552128⟩, 16,
    [⟨⟨24714614260, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15429212011, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨38529524395, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3047745556, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨36572946994, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r88286_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52073590546 104485552128 :=
  path (face J) hinv route10r88286 (by decide +kernel)

/-- Row (2,10), `t = 88562 + 177147z`: buyer `52236381970 + 104485552128z`. -/
def route10r88562 : Chain :=
  ⟨⟨52236381970, 104485552128⟩, 16,
    [⟨⟨38649974635, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11608084882, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r88562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52236381970 104485552128 :=
  path (face J) hinv route10r88562 (by decide +kernel)

/-- Row (2,10), `t = 88605 + 177147z`: buyer `52261744402 + 104485552128z`. -/
def route10r88605 : Chain :=
  ⟨⟨52261744402, 104485552128⟩, 16,
    [⟨⟨44095846834, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨38668740427, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10875583252, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨38668740436, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r88605_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52261744402 104485552128 :=
  path (face J) hinv route10r88605 (by decide +kernel)

/-- Row (2,10), `t = 88620 + 177147z`: buyer `52270591762 + 104485552128z`. -/
def route10r88620 : Chain :=
  ⟨⟨52270591762, 104485552128⟩, 16,
    [⟨⟨44103311794, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨32632273099, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨860421259, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨19337643316, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨36711307243, 73383542784⟩, true, 25, 25⟩], 16⟩

theorem row10r88620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52270591762 104485552128 :=
  path (face J) hinv route10r88620 (by decide +kernel)

/-- Row (2,10), `t = 88623 + 177147z`: buyer `52272361234 + 104485552128z`. -/
def route10r88623 : Chain :=
  ⟨⟨52272361234, 104485552128⟩, 16,
    [⟨⟨44104804786, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21755585179, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨19338297940, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12237516820, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨7251861547, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨12237516667, 24461180928⟩, false, 25, 25⟩], 16⟩

theorem row10r88623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52272361234 104485552128 :=
  path (face J) hinv route10r88623 (by decide +kernel)

/-- Row (2,10), `t = 88677 + 177147z`: buyer `52304211730 + 104485552128z`. -/
def route10r88677 : Chain :=
  ⟨⟨52304211730, 104485552128⟩, 16,
    [⟨⟨38700162235, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r88677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52304211730 104485552128 :=
  path (face J) hinv route10r88677 (by decide +kernel)

/-- Row (2,10), `t = 88683 + 177147z`: buyer `52307750674 + 104485552128z`. -/
def route10r88683 : Chain :=
  ⟨⟨52307750674, 104485552128⟩, 16,
    [⟨⟨41329580779, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨48983206834, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨43540628338, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9675695179, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r88683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52307750674 104485552128 :=
  path (face J) hinv route10r88683 (by decide +kernel)

/-- Row (2,10), `t = 88715 + 177147z`: buyer `52326625042 + 104485552128z`. -/
def route10r88715 : Chain :=
  ⟨⟨52326625042, 104485552128⟩, 16,
    [⟨⟨19358372980, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨31008370420, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨4083406804, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3062555092, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨11628138898, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r88715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52326625042 104485552128 :=
  path (face J) hinv route10r88715 (by decide +kernel)

/-- Row (2,10), `t = 88821 + 177147z`: buyer `52389146386 + 104485552128z`. -/
def route10r88821 : Chain :=
  ⟨⟨52389146386, 104485552128⟩, 16,
    [⟨⟨44203342258, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨20696946715, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨4599321490, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨16353143083, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨302835979, 603979776⟩, true, 26, 26⟩,
     ⟨⟨14536127188, 28991029248⟩, false, 30, 30⟩], 16⟩

theorem row10r88821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52389146386 104485552128 :=
  path (face J) hinv route10r88821 (by decide +kernel)

/-- Row (2,10), `t = 88927 + 177147z`: buyer `52451667730 + 104485552128z`. -/
def route10r88927 : Chain :=
  ⟨⟨52451667730, 104485552128⟩, 16,
    [⟨⟨16372658971, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨215850484, 429981696⟩, true, 16, 16⟩,
     ⟨⟨38809265707, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r88927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52451667730 104485552128 :=
  path (face J) hinv route10r88927 (by decide +kernel)

/-- Row (2,10), `t = 88967 + 177147z`: buyer `52475260690 + 104485552128z`. -/
def route10r88967 : Chain :=
  ⟨⟨52475260690, 104485552128⟩, 16,
    [⟨⟨38826722260, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨191953396, 382205952⟩, false, 19, 19⟩,
     ⟨⟨11661169042, 23219011584⟩, false, 17, 17⟩], 16⟩

theorem row10r88967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52475260690 104485552128 :=
  path (face J) hinv route10r88967 (by decide +kernel)

/-- Row (2,10), `t = 89015 + 177147z`: buyer `52503572242 + 104485552128z`. -/
def route10r89015 : Chain :=
  ⟨⟨52503572242, 104485552128⟩, 16,
    [⟨⟨24918687604, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨15556613995, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨2048607604, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨4855958740, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨36874936882, 73383542784⟩, false, 25, 25⟩], 16⟩

theorem row10r89015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52503572242 104485552128 :=
  path (face J) hinv route10r89015 (by decide +kernel)

/-- Row (2,10), `t = 89062 + 177147z`: buyer `52531293970 + 104485552128z`. -/
def route10r89062 : Chain :=
  ⟨⟨52531293970, 104485552128⟩, 16,
    [⟨⟨38868181579, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨972801739, 1934917632⟩, false, 15, 15⟩,
     ⟨⟨21863352052, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨43726704283, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨41506207579, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r89062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52531293970 104485552128 :=
  path (face J) hinv route10r89062 (by decide +kernel)

/-- Row (2,10), `t = 89151 + 177147z`: buyer `52583788306 + 104485552128z`. -/
def route10r89151 : Chain :=
  ⟨⟨52583788306, 104485552128⟩, 16,
    [⟨⟨31160763442, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨20286955, 40310784⟩, true, 11, 11⟩,
     ⟨⟨38907022420, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r89151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52583788306 104485552128 :=
  path (face J) hinv route10r89151 (by decide +kernel)

/-- Row (2,10), `t = 89223 + 177147z`: buyer `52626255634 + 104485552128z`. -/
def route10r89223 : Chain :=
  ⟨⟨52626255634, 104485552128⟩, 16,
    [⟨⟨44403403186, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨21902874868, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10395309844, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨14601916180, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨38938444219, 77309411328⟩, false, 33, 33⟩], 16⟩

theorem row10r89223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52626255634 104485552128 :=
  path (face J) hinv route10r89223 (by decide +kernel)

/-- Row (2,10), `t = 89224 + 177147z`: buyer `52626845458 + 104485552128z`. -/
def route10r89224 : Chain :=
  ⟨⟨52626845458, 104485552128⟩, 16,
    [⟨⟨19469440315, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨36961515604, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨41581705051, 82556485632⟩, true, 22, 22⟩], 16⟩

theorem row10r89224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52626845458 104485552128 :=
  path (face J) hinv route10r89224 (by decide +kernel)

/-- Row (2,10), `t = 89316 + 177147z`: buyer `52681109266 + 104485552128z`. -/
def route10r89316 : Chain :=
  ⟨⟨52681109266, 104485552128⟩, 16,
    [⟨⟨27749720107, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨19489515355, 38654705664⟩, false, 32, 32⟩], 16⟩

theorem row10r89316_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52681109266 104485552128 :=
  path (face J) hinv route10r89316 (by decide +kernel)

/-- Row (2,10), `t = 89395 + 177147z`: buyer `52727705362 + 104485552128z`. -/
def route10r89395 : Chain :=
  ⟨⟨52727705362, 104485552128⟩, 16,
    [⟨⟨25025063284, 49589822592⟩, false, 7, 7⟩,
     ⟨⟨13887132274, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨244109746, 483729408⟩, true, 13, 13⟩,
     ⟨⟨10972549234, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨9753376852, 19327352832⟩, false, 31, 31⟩], 16⟩

theorem row10r89395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52727705362 104485552128 :=
  path (face J) hinv route10r89395 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row10A
