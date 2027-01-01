import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-19683 lines on rows (2,11)-(2,12): 323+289 new classes

Formalizes the 323+289 new exact face-price Bottom-helper paths of
n-90f0bb95ff on rows (2,11) and (2,12) (t lists in note.md, mod
19683), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 612 whole ternary progressions only (each 1/19683
of its row parameter, not lifts of the 1078+1172 mod-6561 classes,
whose 3234+3516 lifts are excluded; row-11 parents 323, 2726,
2933, 3397, 3455, 4670, 4697, 4913, 5370, 6128, 6416 and
row-12 parents 276, 474, 2148, 2401, 2472, 4848, 5406 mod 6561 have all
three lifts paid by separate certificates, no mod-6561
certificate): no whole row is closed, neither callback is
discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary19683Rows1112
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,11), `t = 98 + 19683z`: buyer `115699474 + 23219011584z`. -/
def route11r98 : Chain :=
  ⟨⟨115699474, 23219011584⟩, 17,
    [⟨⟨96307435, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5423410, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨40629682, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3385810, 679477248⟩, false, 23, 23⟩,
     ⟨⟨25710994, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r98_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115699474 23219011584 :=
  path (face J) hinv route11r98 (by decide +kernel)

/-- Row (2,11), `t = 259 + 19683z`: buyer `305622802 + 23219011584z`. -/
def route11r259 : Chain :=
  ⟨⟨305622802, 23219011584⟩, 17,
    [⟨⟨241479739, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨214648660, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨254398411, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 305622802 23219011584 :=
  path (face J) hinv route11r259 (by decide +kernel)

/-- Row (2,11), `t = 268 + 19683z`: buyer `316239634 + 23219011584z`. -/
def route11r268 : Chain :=
  ⟨⟨316239634, 23219011584⟩, 17,
    [⟨⟨266827186, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨65808946, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨197426836, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨296140267, 21743271936⟩, true, 28, 28⟩], 17⟩

theorem row11r268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 316239634 23219011584 :=
  path (face J) hinv route11r268 (by decide +kernel)

/-- Row (2,11), `t = 320 + 19683z`: buyer `377581330 + 23219011584z`. -/
def route11r320 : Chain :=
  ⟨⟨377581330, 23219011584⟩, 17,
    [⟨⟨314296219, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 377581330 23219011584 :=
  path (face J) hinv route11r320 (by decide +kernel)

/-- Row (2,11), `t = 323 + 19683z`: buyer `381120274 + 23219011584z`. -/
def route11r323 : Chain :=
  ⟨⟨381120274, 23219011584⟩, 17,
    [⟨⟨31760020, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨79310539, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨89224363, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨317242459, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨79310260, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨84693394, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 381120274 23219011584 :=
  path (face J) hinv route11r323 (by decide +kernel)

/-- Row (2,11), `t = 387 + 19683z`: buyer `456617746 + 23219011584z`. -/
def route11r387 : Chain :=
  ⟨⟨456617746, 23219011584⟩, 17,
    [⟨⟨135294130, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨23755348, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3340594, 169869312⟩, false, 21, 21⟩,
     ⟨⟨60130738, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨285064210, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 456617746 23219011584 :=
  path (face J) hinv route11r387 (by decide +kernel)

/-- Row (2,11), `t = 528 + 19683z`: buyer `622948114 + 23219011584z`. -/
def route11r528 : Chain :=
  ⟨⟨622948114, 23219011584⟩, 17,
    [⟨⟨291677554, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11536075, 429981696⟩, false, 16, 16⟩,
     ⟨⟨138432907, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨518537899, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨492205915, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 622948114 23219011584 :=
  path (face J) hinv route11r528 (by decide +kernel)

/-- Row (2,11), `t = 573 + 19683z`: buyer `676032274 + 23219011584z`. -/
def route11r573 : Chain :=
  ⟨⟨676032274, 23219011584⟩, 17,
    [⟨⟨570402226, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨633065419, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6594427, 226492416⟩, false, 23, 23⟩,
     ⟨⟨281362411, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 676032274 23219011584 :=
  path (face J) hinv route11r573 (by decide +kernel)

/-- Row (2,11), `t = 652 + 19683z`: buyer `769224466 + 23219011584z`. -/
def route11r652 : Chain :=
  ⟨⟨769224466, 23219011584⟩, 17,
    [⟨⟨101297044, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨10004626, 301989888⟩, true, 25, 25⟩,
     ⟨⟨120055762, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨640297396, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r652_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 769224466 23219011584 :=
  path (face J) hinv route11r652 (by decide +kernel)

/-- Row (2,11), `t = 763 + 19683z`: buyer `900165394 + 23219011584z`. -/
def route11r763 : Chain :=
  ⟨⟨900165394, 23219011584⟩, 17,
    [⟨⟨187322932, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨46830763, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨210738034, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨280984411, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 900165394 23219011584 :=
  path (face J) hinv route11r763 (by decide +kernel)

/-- Row (2,11), `t = 834 + 19683z`: buyer `983920402 + 23219011584z`. -/
def route11r834 : Chain :=
  ⟨⟨983920402, 23219011584⟩, 17,
    [⟨⟨230346235, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨291531979, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨307128340, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨819008884, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 983920402 23219011584 :=
  path (face J) hinv route11r834 (by decide +kernel)

/-- Row (2,11), `t = 877 + 19683z`: buyer `1034645266 + 23219011584z`. -/
def route11r877 : Chain :=
  ⟨⟨1034645266, 23219011584⟩, 17,
    [⟨⟨306561547, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨645923899, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨51093586, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨153280756, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨430615963, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r877_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1034645266 23219011584 :=
  path (face J) hinv route11r877 (by decide +kernel)

/-- Row (2,11), `t = 987 + 19683z`: buyer `1164406546 + 23219011584z`. -/
def route11r987 : Chain :=
  ⟨⟨1164406546, 23219011584⟩, 17,
    [⟨⟨613349947, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨969244363, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1164406546 23219011584 :=
  path (face J) hinv route11r987 (by decide +kernel)

/-- Row (2,11), `t = 996 + 19683z`: buyer `1175023378 + 23219011584z`. -/
def route11r996 : Chain :=
  ⟨⟨1175023378, 23219011584⟩, 17,
    [⟨⟨61130107, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨978080626, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1100341963, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1175023378 23219011584 :=
  path (face J) hinv route11r996 (by decide +kernel)

/-- Row (2,11), `t = 1078 + 19683z`: buyer `1271754514 + 23219011584z`. -/
def route11r1078 : Chain :=
  ⟨⟨1271754514, 23219011584⟩, 17,
    [⟨⟨334947691, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨66162475, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1058600107, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r1078_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1271754514 23219011584 :=
  path (face J) hinv route11r1078 (by decide +kernel)

/-- Row (2,11), `t = 1150 + 19683z`: buyer `1356689170 + 23219011584z`. -/
def route11r1150 : Chain :=
  ⟨⟨1356689170, 23219011584⟩, 17,
    [⟨⟨476423083, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨564649579, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r1150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1356689170 23219011584 :=
  path (face J) hinv route11r1150 (by decide +kernel)

/-- Row (2,11), `t = 1351 + 19683z`: buyer `1593798418 + 23219011584z`. -/
def route11r1351 : Chain :=
  ⟨⟨1593798418, 23219011584⟩, 17,
    [⟨⟨1259297515, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨995000500, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1326667339, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r1351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1593798418 23219011584 :=
  path (face J) hinv route11r1351 (by decide +kernel)

/-- Row (2,11), `t = 1353 + 19683z`: buyer `1596157714 + 23219011584z`. -/
def route11r1353 : Chain :=
  ⟨⟨1596157714, 23219011584⟩, 17,
    [⟨⟨664315579, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨35032267, 509607936⟩, true, 21, 21⟩,
     ⟨⟨373677490, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨747355051, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r1353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1596157714 23219011584 :=
  path (face J) hinv route11r1353 (by decide +kernel)

/-- Row (2,11), `t = 1392 + 19683z`: buyer `1642163986 + 23219011584z`. -/
def route11r1392 : Chain :=
  ⟨⟨1642163986, 23219011584⟩, 17,
    [⟨⟨768896146, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨76976434, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨288336043, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨683463259, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r1392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1642163986 23219011584 :=
  path (face J) hinv route11r1392 (by decide +kernel)

/-- Row (2,11), `t = 1510 + 19683z`: buyer `1781362450 + 23219011584z`. -/
def route11r1510 : Chain :=
  ⟨⟨1781362450, 23219011584⟩, 17,
    [⟨⟨703748107, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨58645675, 764411904⟩, true, 20, 20⟩,
     ⟨⟨556047892, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1482792724, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨741397204, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r1510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1781362450 23219011584 :=
  path (face J) hinv route11r1510 (by decide +kernel)

/-- Row (2,11), `t = 1609 + 19683z`: buyer `1898147602 + 23219011584z`. -/
def route11r1609 : Chain :=
  ⟨⟨1898147602, 23219011584⟩, 17,
    [⟨⟨1601562034, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨197500699, 2415919104⟩, true, 28, 28⟩], 17⟩

theorem row11r1609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1898147602 23219011584 :=
  path (face J) hinv route11r1609 (by decide +kernel)

/-- Row (2,11), `t = 1624 + 19683z`: buyer `1915842322 + 23219011584z`. -/
def route11r1624 : Chain :=
  ⟨⟨1915842322, 23219011584⟩, 17,
    [⟨⟨1594734571, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r1624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1915842322 23219011584 :=
  path (face J) hinv route11r1624 (by decide +kernel)

/-- Row (2,11), `t = 1783 + 19683z`: buyer `2103406354 + 23219011584z`. -/
def route11r1783 : Chain :=
  ⟨⟨2103406354, 23219011584⟩, 17,
    [⟨⟨875430802, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨492429835, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1969719346, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r1783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2103406354 23219011584 :=
  path (face J) hinv route11r1783 (by decide +kernel)

/-- Row (2,11), `t = 1806 + 19683z`: buyer `2130538258 + 23219011584z`. -/
def route11r1806 : Chain :=
  ⟨⟨2130538258, 23219011584⟩, 17,
    [⟨⟨1797641650, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨997563403, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨41565115, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1773446059, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r1806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2130538258 23219011584 :=
  path (face J) hinv route11r1806 (by decide +kernel)

/-- Row (2,11), `t = 1905 + 19683z`: buyer `2247323410 + 23219011584z`. -/
def route11r1905 : Chain :=
  ⟨⟨2247323410, 23219011584⟩, 17,
    [⟨⟨263061172, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨935328628, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1775662939, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r1905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2247323410 23219011584 :=
  path (face J) hinv route11r1905 (by decide +kernel)

/-- Row (2,11), `t = 1927 + 19683z`: buyer `2273275666 + 23219011584z`. -/
def route11r1927 : Chain :=
  ⟨⟨2273275666, 23219011584⟩, 17,
    [⟨⟨1918076338, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨236532466, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨798297076, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨1892259739, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r1927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2273275666 23219011584 :=
  path (face J) hinv route11r1927 (by decide +kernel)

/-- Row (2,11), `t = 1986 + 19683z`: buyer `2342874898 + 23219011584z`. -/
def route11r1986 : Chain :=
  ⟨⟨2342874898, 23219011584⟩, 17,
    [⟨⟨365661307, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1950193819, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1096984027, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1950193684, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r1986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2342874898 23219011584 :=
  path (face J) hinv route11r1986 (by decide +kernel)

/-- Row (2,11), `t = 2014 + 19683z`: buyer `2375905042 + 23219011584z`. -/
def route11r2014 : Chain :=
  ⟨⟨2375905042, 23219011584⟩, 17,
    [⟨⟨1112449339, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨92704114, 905969664⟩, true, 25, 25⟩,
     ⟨⟨494421940, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r2014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2375905042 23219011584 :=
  path (face J) hinv route11r2014 (by decide +kernel)

/-- Row (2,11), `t = 2042 + 19683z`: buyer `2408935186 + 23219011584z`. -/
def route11r2042 : Chain :=
  ⟨⟨2408935186, 23219011584⟩, 17,
    [⟨⟨200744596, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨2005181803, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨375971572, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨375971563, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨535318930, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r2042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2408935186 23219011584 :=
  path (face J) hinv route11r2042 (by decide +kernel)

/-- Row (2,11), `t = 2238 + 19683z`: buyer `2640146194 + 23219011584z`. -/
def route11r2238 : Chain :=
  ⟨⟨2640146194, 23219011584⟩, 17,
    [⟨⟨463564756, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨549410068, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨463564747, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨927129547, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2197640404, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1098820180, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r2238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2640146194 23219011584 :=
  path (face J) hinv route11r2238 (by decide +kernel)

/-- Row (2,11), `t = 2285 + 19683z`: buyer `2695589650 + 23219011584z`. -/
def route11r2285 : Chain :=
  ⟨⟨2695589650, 23219011584⟩, 17,
    [⟨⟨224632468, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨2243791243, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2396079892, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨16639435, 143327232⟩, true, 16, 16⟩,
     ⟨⟨599019922, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r2285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2695589650 23219011584 :=
  path (face J) hinv route11r2285 (by decide +kernel)

/-- Row (2,11), `t = 2355 + 19683z`: buyer `2778165010 + 23219011584z`. -/
def route11r2355 : Chain :=
  ⟨⟨2778165010, 23219011584⟩, 17,
    [⟨⟨1951194043, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨144532891, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨578131579, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r2355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2778165010 23219011584 :=
  path (face J) hinv route11r2355 (by decide +kernel)

/-- Row (2,11), `t = 2510 + 19683z`: buyer `2961010450 + 23219011584z`. -/
def route11r2510 : Chain :=
  ⟨⟨2961010450, 23219011584⟩, 17,
    [⟨⟨246750868, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨77022676, 603979776⟩, true, 26, 26⟩,
     ⟨⟨115534036, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1848544075, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨658002322, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r2510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2961010450 23219011584 :=
  path (face J) hinv route11r2510 (by decide +kernel)

/-- Row (2,11), `t = 2532 + 19683z`: buyer `2986962706 + 23219011584z`. -/
def route11r2532 : Chain :=
  ⟨⟨2986962706, 23219011584⟩, 17,
    [⟨⟨2520249778, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2486328139, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨147504331, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨524459890, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2486328148, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r2532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2986962706 23219011584 :=
  path (face J) hinv route11r2532 (by decide +kernel)

/-- Row (2,11), `t = 2645 + 19683z`: buyer `3120262930 + 23219011584z`. -/
def route11r2645 : Chain :=
  ⟨⟨3120262930, 23219011584⟩, 17,
    [⟨⟨260021908, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨649321588, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨730486900, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨30436939, 226492416⟩, false, 23, 23⟩,
     ⟨⟨693391762, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r2645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3120262930 23219011584 :=
  path (face J) hinv route11r2645 (by decide +kernel)

/-- Row (2,11), `t = 2655 + 19683z`: buyer `3132059410 + 23219011584z`. -/
def route11r2655 : Chain :=
  ⟨⟨3132059410, 23219011584⟩, 17,
    [⟨⟨2642675122, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨824904532, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2864251, 21233664⟩, false, 18, 18⟩,
     ⟨⟨1099872658, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2607105691, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r2655_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3132059410 23219011584 :=
  path (face J) hinv route11r2655 (by decide +kernel)

/-- Row (2,11), `t = 2715 + 19683z`: buyer `3202838290 + 23219011584z`. -/
def route11r2715 : Chain :=
  ⟨⟨3202838290, 23219011584⟩, 17,
    [⟨⟨1499637106, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1333010827, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨666505387, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2530637659, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r2715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3202838290 23219011584 :=
  path (face J) hinv route11r2715 (by decide +kernel)

/-- Row (2,11), `t = 2726 + 19683z`: buyer `3215814418 + 23219011584z`. -/
def route11r2726 : Chain :=
  ⟨⟨3215814418, 23219011584⟩, 17,
    [⟨⟨267984532, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1338411403, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨714625426, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r2726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3215814418 23219011584 :=
  path (face J) hinv route11r2726 (by decide +kernel)

/-- Row (2,11), `t = 2837 + 19683z`: buyer `3346755346 + 23219011584z`. -/
def route11r2837 : Chain :=
  ⟨⟨3346755346, 23219011584⟩, 17,
    [⟨⟨2974893643, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2785817179, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r2837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3346755346 23219011584 :=
  path (face J) hinv route11r2837 (by decide +kernel)

/-- Row (2,11), `t = 2896 + 19683z`: buyer `3416354578 + 23219011584z`. -/
def route11r2896 : Chain :=
  ⟨⟨3416354578, 23219011584⟩, 17,
    [⟨⟨1421875540, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨266601970, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨2843751124, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r2896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3416354578 23219011584 :=
  path (face J) hinv route11r2896 (by decide +kernel)

/-- Row (2,11), `t = 2933 + 19683z`: buyer `3460001554 + 23219011584z`. -/
def route11r2933 : Chain :=
  ⟨⟨3460001554, 23219011584⟩, 17,
    [⟨⟨1440041275, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨360010324, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6328306, 42467328⟩, false, 19, 19⟩,
     ⟨⟨768889234, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r2933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3460001554 23219011584 :=
  path (face J) hinv route11r2933 (by decide +kernel)

/-- Row (2,11), `t = 3034 + 19683z`: buyer `3579146002 + 23219011584z`. -/
def route11r3034 : Chain :=
  ⟨⟨3579146002, 23219011584⟩, 17,
    [⟨⟨2234443195, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨167772466, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨1060487668, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨3351664306, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨837916210, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1489628818, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r3034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3579146002 23219011584 :=
  path (face J) hinv route11r3034 (by decide +kernel)

/-- Row (2,11), `t = 3148 + 19683z`: buyer `3713625874 + 23219011584z`. -/
def route11r3148 : Chain :=
  ⟨⟨3713625874, 23219011584⟩, 17,
    [⟨⟨978074290, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨193199860, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨869399515, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1545598900, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r3148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3713625874 23219011584 :=
  path (face J) hinv route11r3148 (by decide +kernel)

/-- Row (2,11), `t = 3216 + 19683z`: buyer `3793841938 + 23219011584z`. -/
def route11r3216 : Chain :=
  ⟨⟨3793841938, 23219011584⟩, 17,
    [⟨⟨2368476820, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1776357739, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨93675115, 573308928⟩, true, 18, 18⟩,
     ⟨⟨789492331, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1578984562, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r3216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3793841938 23219011584 :=
  path (face J) hinv route11r3216 (by decide +kernel)

/-- Row (2,11), `t = 3260 + 19683z`: buyer `3845746450 + 23219011584z`. -/
def route11r3260 : Chain :=
  ⟨⟨3845746450, 23219011584⟩, 17,
    [⟨⟨1709220628, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨11869588, 71663616⟩, true, 15, 15⟩,
     ⟨⟨600220180, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨3201174100, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3845746450 23219011584 :=
  path (face J) hinv route11r3260 (by decide +kernel)

/-- Row (2,11), `t = 3324 + 19683z`: buyer `3921243922 + 23219011584z`. -/
def route11r3324 : Chain :=
  ⟨⟨3921243922, 23219011584⟩, 17,
    [⟨⟨2065511179, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨408002203, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨114750667, 679477248⟩, true, 23, 23⟩,
     ⟨⟨774566740, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨918004978, 5435817984⟩, false, 26, 26⟩], 17⟩

theorem row11r3324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3921243922 23219011584 :=
  path (face J) hinv route11r3324 (by decide +kernel)

/-- Row (2,11), `t = 3397 + 19683z`: buyer `4007358226 + 23219011584z`. -/
def route11r3397 : Chain :=
  ⟨⟨4007358226, 23219011584⟩, 17,
    [⟨⟨3381208498, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2501774002, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3335698612, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨78180436, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1030699, 5971968⟩, false, 13, 13⟩,
     ⟨⟨58635307, 339738624⟩, true, 22, 22⟩,
     ⟨⟨2501774011, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r3397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4007358226 23219011584 :=
  path (face J) hinv route11r3397 (by decide +kernel)

/-- Row (2,11), `t = 3455 + 19683z`: buyer `4075777810 + 23219011584z`. -/
def route11r3455 : Chain :=
  ⟨⟨4075777810, 23219011584⟩, 17,
    [⟨⟨339648148, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1696325419, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨67090996, 382205952⟩, true, 19, 19⟩,
     ⟨⟨39757618, 226492416⟩, false, 23, 23⟩,
     ⟨⟨848162548, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨905728402, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r3455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4075777810 23219011584 :=
  path (face J) hinv route11r3455 (by decide +kernel)

/-- Row (2,11), `t = 3525 + 19683z`: buyer `4158353170 + 23219011584z`. -/
def route11r3525 : Chain :=
  ⟨⟨4158353170, 23219011584⟩, 17,
    [⟨⟨1298019691, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨77006539, 429981696⟩, true, 16, 16⟩,
     ⟨⟨216336619, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨486757387, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨3285612379, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r3525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4158353170 23219011584 :=
  path (face J) hinv route11r3525 (by decide +kernel)

/-- Row (2,11), `t = 3565 + 19683z`: buyer `4205539090 + 23219011584z`. -/
def route11r3565 : Chain :=
  ⟨⟨4205539090, 23219011584⟩, 17,
    [⟨⟨984561490, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨738421138, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1661447755, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨92302642, 509607936⟩, false, 21, 21⟩,
     ⟨⟨3500663131, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3565_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4205539090 23219011584 :=
  path (face J) hinv route11r3565 (by decide +kernel)

/-- Row (2,11), `t = 3617 + 19683z`: buyer `4266880786 + 23219011584z`. -/
def route11r3617 : Chain :=
  ⟨⟨4266880786, 23219011584⟩, 17,
    [⟨⟨3551723506, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1331896276, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1997844427, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨13873915, 75497472⟩, true, 23, 23⟩,
     ⟨⟨948195730, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r3617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4266880786 23219011584 :=
  path (face J) hinv route11r3617 (by decide +kernel)

/-- Row (2,11), `t = 3662 + 19683z`: buyer `4319964946 + 23219011584z`. -/
def route11r3662 : Chain :=
  ⟨⟨4319964946, 23219011584⟩, 17,
    [⟨⟨359997076, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1797955282, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3839969044, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨26666443, 143327232⟩, true, 16, 16⟩,
     ⟨⟨959992210, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r3662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4319964946 23219011584 :=
  path (face J) hinv route11r3662 (by decide +kernel)

/-- Row (2,11), `t = 3705 + 19683z`: buyer `4370689810 + 23219011584z`. -/
def route11r3705 : Chain :=
  ⟨⟨4370689810, 23219011584⟩, 17,
    [⟨⟨3638133460, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1819066132, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨383709403, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1151128180, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r3705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4370689810 23219011584 :=
  path (face J) hinv route11r3705 (by decide +kernel)

/-- Row (2,11), `t = 3747 + 19683z`: buyer `4420235026 + 23219011584z`. -/
def route11r3747 : Chain :=
  ⟨⟨4420235026, 23219011584⟩, 17,
    [⟨⟨1552236148, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨258706027, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3679374619, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4420235026 23219011584 :=
  path (face J) hinv route11r3747 (by decide +kernel)

/-- Row (2,11), `t = 3762 + 19683z`: buyer `4437929746 + 23219011584z`. -/
def route11r3762 : Chain :=
  ⟨⟨4437929746, 23219011584⟩, 17,
    [⟨⟨1314942130, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨692644411, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1847051794, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r3762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4437929746 23219011584 :=
  path (face J) hinv route11r3762 (by decide +kernel)

/-- Row (2,11), `t = 3814 + 19683z`: buyer `4499271442 + 23219011584z`. -/
def route11r3814 : Chain :=
  ⟨⟨4499271442, 23219011584⟩, 17,
    [⟨⟨2135396404, 11019960576⟩, false, 8, 8⟩,
     ⟨⟨1872582004, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4213309771, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4213309780, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1404436555, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨2808873010, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r3814_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4499271442 23219011584 :=
  path (face J) hinv route11r3814 (by decide +kernel)

/-- Row (2,11), `t = 3868 + 19683z`: buyer `4562972434 + 23219011584z`. -/
def route11r3868 : Chain :=
  ⟨⟨4562972434, 23219011584⟩, 17,
    [⟨⟨2848641202, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1899094132, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3798188299, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r3868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4562972434 23219011584 :=
  path (face J) hinv route11r3868 (by decide +kernel)

/-- Row (2,11), `t = 3940 + 19683z`: buyer `4647907090 + 23219011584z`. -/
def route11r3940 : Chain :=
  ⟨⟨4647907090, 23219011584⟩, 17,
    [⟨⟨1934443675, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r3940_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4647907090 23219011584 :=
  path (face J) hinv route11r3940 (by decide +kernel)

/-- Row (2,11), `t = 3944 + 19683z`: buyer `4652625682 + 23219011584z`. -/
def route11r3944 : Chain :=
  ⟨⟨4652625682, 23219011584⟩, 17,
    [⟨⟨2067833620, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨1936407538, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r3944_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4652625682 23219011584 :=
  path (face J) hinv route11r3944 (by decide +kernel)

/-- Row (2,11), `t = 3970 + 19683z`: buyer `4683296530 + 23219011584z`. -/
def route11r3970 : Chain :=
  ⟨⟨4683296530, 23219011584⟩, 17,
    [⟨⟨2923758964, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1096409620, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨974586322, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r3970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4683296530 23219011584 :=
  path (face J) hinv route11r3970 (by decide +kernel)

/-- Row (2,11), `t = 3985 + 19683z`: buyer `4700991250 + 23219011584z`. -/
def route11r3985 : Chain :=
  ⟨⟨4700991250, 23219011584⟩, 17,
    [⟨⟨1650828187, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨220358962, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨51588379, 254803968⟩, false, 20, 20⟩,
     ⟨⟨489134260, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨978268564, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r3985_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4700991250 23219011584 :=
  path (face J) hinv route11r3985 (by decide +kernel)

/-- Row (2,11), `t = 4033 + 19683z`: buyer `4757614354 + 23219011584z`. -/
def route11r4033 : Chain :=
  ⟨⟨4757614354, 23219011584⟩, 17,
    [⟨⟨4014237106, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨1980103474, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨495025867, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3341424619, 16307453952⟩, true, 26, 26⟩], 17⟩

theorem row11r4033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4757614354 23219011584 :=
  path (face J) hinv route11r4033 (by decide +kernel)

/-- Row (2,11), `t = 4111 + 19683z`: buyer `4849626898 + 23219011584z`. -/
def route11r4111 : Chain :=
  ⟨⟨4849626898, 23219011584⟩, 17,
    [⟨⟨4036797595, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r4111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4849626898 23219011584 :=
  path (face J) hinv route11r4111 (by decide +kernel)

/-- Row (2,11), `t = 4113 + 19683z`: buyer `4851986194 + 23219011584z`. -/
def route11r4113 : Chain :=
  ⟨⟨4851986194, 23219011584⟩, 17,
    [⟨⟨1437625522, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨252422587, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4038761458, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r4113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4851986194 23219011584 :=
  path (face J) hinv route11r4113 (by decide +kernel)

/-- Row (2,11), `t = 4191 + 19683z`: buyer `4943998738 + 23219011584z`. -/
def route11r4191 : Chain :=
  ⟨⟨4943998738, 23219011584⟩, 17,
    [⟨⟨4115352052, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1543257019, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1302123124, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r4191_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4943998738 23219011584 :=
  path (face J) hinv route11r4191 (by decide +kernel)

/-- Row (2,11), `t = 4213 + 19683z`: buyer `4969950994 + 23219011584z`. -/
def route11r4213 : Chain :=
  ⟨⟨4969950994, 23219011584⟩, 17,
    [⟨⟨4654073908, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨872638930, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2068477291, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r4213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4969950994 23219011584 :=
  path (face J) hinv route11r4213 (by decide +kernel)

/-- Row (2,11), `t = 4215 + 19683z`: buyer `4972310290 + 23219011584z`. -/
def route11r4215 : Chain :=
  ⟨⟨4972310290, 23219011584⟩, 17,
    [⟨⟨4195386802, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2069459218, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1746106219, 8153726976⟩, false, 25, 25⟩], 17⟩

theorem row11r4215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4972310290 23219011584 :=
  path (face J) hinv route11r4215 (by decide +kernel)

/-- Row (2,11), `t = 4219 + 19683z`: buyer `4977028882 + 23219011584z`. -/
def route11r4219 : Chain :=
  ⟨⟨4977028882, 23219011584⟩, 17,
    [⟨⟨4199368114, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨4660701931, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4660701940, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨517855771, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r4219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4977028882 23219011584 :=
  path (face J) hinv route11r4219 (by decide +kernel)

/-- Row (2,11), `t = 4240 + 19683z`: buyer `5001801490 + 23219011584z`. -/
def route11r4240 : Chain :=
  ⟨⟨5001801490, 23219011584⟩, 17,
    [⟨⟨2081733364, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8131771, 37748736⟩, true, 22, 22⟩,
     ⟨⟨260216587, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨780650011, 3623878656⟩, false, 27, 27⟩], 17⟩

theorem row11r4240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5001801490 23219011584 :=
  path (face J) hinv route11r4240 (by decide +kernel)

/-- Row (2,11), `t = 4261 + 19683z`: buyer `5026574098 + 23219011584z`. -/
def route11r4261 : Chain :=
  ⟨⟨5026574098, 23219011584⟩, 17,
    [⟨⟨4184087284, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1046021554, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨1569032731, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r4261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5026574098 23219011584 :=
  path (face J) hinv route11r4261 (by decide +kernel)

/-- Row (2,11), `t = 4596 + 19683z`: buyer `5421756178 + 23219011584z`. -/
def route11r4596 : Chain :=
  ⟨⟨5421756178, 23219011584⟩, 17,
    [⟨⟨2256517108, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨535482091, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨2141928370, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨4513034251, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r4596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5421756178 23219011584 :=
  path (face J) hinv route11r4596 (by decide +kernel)

/-- Row (2,11), `t = 4668 + 19683z`: buyer `5506690834 + 23219011584z`. -/
def route11r4668 : Chain :=
  ⟨⟨5506690834, 23219011584⟩, 17,
    [⟨⟨2291866651, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r4668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5506690834 23219011584 :=
  path (face J) hinv route11r4668 (by decide +kernel)

/-- Row (2,11), `t = 4670 + 19683z`: buyer `5509050130 + 23219011584z`. -/
def route11r4670 : Chain :=
  ⟨⟨5509050130, 23219011584⟩, 17,
    [⟨⟨459087508, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨2292848587, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1719636436, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1224233362, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r4670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5509050130 23219011584 :=
  path (face J) hinv route11r4670 (by decide +kernel)

/-- Row (2,11), `t = 4697 + 19683z`: buyer `5540900626 + 23219011584z`. -/
def route11r4697 : Chain :=
  ⟨⟨5540900626, 23219011584⟩, 17,
    [⟨⟨461741716, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨4612209364, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2306104795, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2918663956, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨288263026, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1231311250, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r4697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5540900626 23219011584 :=
  path (face J) hinv route11r4697 (by decide +kernel)

/-- Row (2,11), `t = 4713 + 19683z`: buyer `5559774994 + 23219011584z`. -/
def route11r4713 : Chain :=
  ⟨⟨5559774994, 23219011584⟩, 17,
    [⟨⟨1156980043, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2144971, 8957952⟩, false, 12, 12⟩,
     ⟨⟨1952401330, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨108465940, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1156980052, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r4713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5559774994 23219011584 :=
  path (face J) hinv route11r4713 (by decide +kernel)

/-- Row (2,11), `t = 4726 + 19683z`: buyer `5575110418 + 23219011584z`. -/
def route11r4726 : Chain :=
  ⟨⟨5575110418, 23219011584⟩, 17,
    [⟨⟨2320342642, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨367085458, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨1651884562, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2936683675, 12230590464⟩, true, 24, 24⟩], 17⟩

theorem row11r4726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5575110418 23219011584 :=
  path (face J) hinv route11r4726 (by decide +kernel)

/-- Row (2,11), `t = 4913 + 19683z`: buyer `5795704594 + 23219011584z`. -/
def route11r4913 : Chain :=
  ⟨⟨5795704594, 23219011584⟩, 17,
    [⟨⟨482975380, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨965950795, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨2412153298, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨429311476, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨1809114994, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨678417940, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1287934354, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r4913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5795704594 23219011584 :=
  path (face J) hinv route11r4913 (by decide +kernel)

/-- Row (2,11), `t = 4947 + 19683z`: buyer `5835812626 + 23219011584z`. -/
def route11r4947 : Chain :=
  ⟨⟨5835812626, 23219011584⟩, 17,
    [⟨⟨3074008267, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2732451787, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨607211515, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r4947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5835812626 23219011584 :=
  path (face J) hinv route11r4947 (by decide +kernel)

/-- Row (2,11), `t = 4958 + 19683z`: buyer `5848788754 + 23219011584z`. -/
def route11r4958 : Chain :=
  ⟨⟨5848788754, 23219011584⟩, 17,
    [⟨⟨487399060, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨4868493490, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1369263826, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨1299730834, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r4958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5848788754 23219011584 :=
  path (face J) hinv route11r4958 (by decide +kernel)

/-- Row (2,11), `t = 5001 + 19683z`: buyer `5899513618 + 23219011584z`. -/
def route11r5001 : Chain :=
  ⟨⟨5899513618, 23219011584⟩, 17,
    [⟨⟨613839547, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨582668011, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨2455358203, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r5001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5899513618 23219011584 :=
  path (face J) hinv route11r5001 (by decide +kernel)

/-- Row (2,11), `t = 5120 + 19683z`: buyer `6039891730 + 23219011584z`. -/
def route11r5120 : Chain :=
  ⟨⟨6039891730, 23219011584⟩, 17,
    [⟨⟨503324308, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨157111444, 603979776⟩, true, 26, 26⟩,
     ⟨⟨11046898, 42467328⟩, false, 19, 19⟩,
     ⟨⟨1342198162, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r5120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6039891730 23219011584 :=
  path (face J) hinv route11r5120 (by decide +kernel)

/-- Row (2,11), `t = 5142 + 19683z`: buyer `6065843986 + 23219011584z`. -/
def route11r5142 : Chain :=
  ⟨⟨6065843986, 23219011584⟩, 17,
    [⟨⟨3195177076, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨5049168715, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r5142_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6065843986 23219011584 :=
  path (face J) hinv route11r5142 (by decide +kernel)

/-- Row (2,11), `t = 5163 + 19683z`: buyer `6090616594 + 23219011584z`. -/
def route11r5163 : Chain :=
  ⟨⟨6090616594, 23219011584⟩, 17,
    [⟨⟨5069789236, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨950585419, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨2534894452, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨534704347, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1604113012, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r5163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6090616594 23219011584 :=
  path (face J) hinv route11r5163 (by decide +kernel)

/-- Row (2,11), `t = 5318 + 19683z`: buyer `6273462034 + 23219011584z`. -/
def route11r5318 : Chain :=
  ⟨⟨6273462034, 23219011584⟩, 17,
    [⟨⟨522788500, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨5221988722, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5576410900, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨34422283, 127401984⟩, false, 19, 19⟩,
     ⟨⟨1394102674, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r5318_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6273462034 23219011584 :=
  path (face J) hinv route11r5318 (by decide +kernel)

/-- Row (2,11), `t = 5370 + 19683z`: buyer `6334803730 + 23219011584z`. -/
def route11r5370 : Chain :=
  ⟨⟨6334803730, 23219011584⟩, 17,
    [⟨⟨5273048980, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2966090059, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨156414907, 573308928⟩, false, 18, 18⟩,
     ⟨⟨5932180171, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r5370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6334803730 23219011584 :=
  path (face J) hinv route11r5370 (by decide +kernel)

/-- Row (2,11), `t = 5390 + 19683z`: buyer `6358396690 + 23219011584z`. -/
def route11r5390 : Chain :=
  ⟨⟨6358396690, 23219011584⟩, 17,
    [⟨⟨529866388, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨176622130, 644972544⟩, false, 15, 15⟩,
     ⟨⟨2646343828, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2119465684, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨176622139, 644972544⟩, true, 15, 15⟩,
     ⟨⟨627989851, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨74512468, 272097792⟩, true, 9, 9⟩,
     ⟨⟨496189387, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨6209371, 22674816⟩, true, 7, 7⟩,
     ⟨⟨1412977042, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r5390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6358396690 23219011584 :=
  path (face J) hinv route11r5390 (by decide +kernel)

/-- Row (2,11), `t = 5415 + 19683z`: buyer `6387887890 + 23219011584z`. -/
def route11r5415 : Chain :=
  ⟨⟨6387887890, 23219011584⟩, 17,
    [⟨⟨5317235947, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r5415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6387887890 23219011584 :=
  path (face J) hinv route11r5415 (by decide +kernel)

/-- Row (2,11), `t = 5506 + 19683z`: buyer `6495235858 + 23219011584z`. -/
def route11r5506 : Chain :=
  ⟨⟨6495235858, 23219011584⟩, 17,
    [⟨⟨2703295828, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨337912084, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨253434034, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3041207218, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5406591691, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r5506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6495235858 23219011584 :=
  path (face J) hinv route11r5506 (by decide +kernel)

/-- Row (2,11), `t = 5547 + 19683z`: buyer `6543601426 + 23219011584z`. -/
def route11r5547 : Chain :=
  ⟨⟨6543601426, 23219011584⟩, 17,
    [⟨⟨1021284532, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1893403, 6718464⟩, false, 10, 10⟩,
     ⟨⟨2723425435, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r5547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6543601426 23219011584 :=
  path (face J) hinv route11r5547 (by decide +kernel)

/-- Row (2,11), `t = 5804 + 19683z`: buyer `6846770962 + 23219011584z`. -/
def route11r5804 : Chain :=
  ⟨⟨6846770962, 23219011584⟩, 17,
    [⟨⟨570564244, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨541590292, 1836660096⟩, false, 7, 7⟩,
     ⟨⟨712400914, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨507168244, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨2849603698, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1068601204, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6686299, 22674816⟩, true, 7, 7⟩,
     ⟨⟨1521504658, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r5804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6846770962 23219011584 :=
  path (face J) hinv route11r5804 (by decide +kernel)

/-- Row (2,11), `t = 5839 + 19683z`: buyer `6888058642 + 23219011584z`. -/
def route11r5839 : Chain :=
  ⟨⟨6888058642, 23219011584⟩, 17,
    [⟨⟨3628277803, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨89587090, 301989888⟩, true, 25, 25⟩,
     ⟨⟨5733574795, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r5839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6888058642 23219011584 :=
  path (face J) hinv route11r5839 (by decide +kernel)

/-- Row (2,11), `t = 5847 + 19683z`: buyer `6897495826 + 23219011584z`. -/
def route11r5847 : Chain :=
  ⟨⟨6897495826, 23219011584⟩, 17,
    [⟨⟨1076518162, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨127731403, 429981696⟩, true, 16, 16⟩,
     ⟨⟨2870715124, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r5847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6897495826 23219011584 :=
  path (face J) hinv route11r5847 (by decide +kernel)

/-- Row (2,11), `t = 5870 + 19683z`: buyer `6924627730 + 23219011584z`. -/
def route11r5870 : Chain :=
  ⟨⟨6924627730, 23219011584⟩, 17,
    [⟨⟨577052308, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨911885131, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨810564562, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨5764014667, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r5870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6924627730 23219011584 :=
  path (face J) hinv route11r5870 (by decide +kernel)

/-- Row (2,11), `t = 5911 + 19683z`: buyer `6972993298 + 23219011584z`. -/
def route11r5911 : Chain :=
  ⟨⟨6972993298, 23219011584⟩, 17,
    [⟨⟨5883463090, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨918254260, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨5804274196, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2902136923, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r5911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6972993298 23219011584 :=
  path (face J) hinv route11r5911 (by decide +kernel)

/-- Row (2,11), `t = 5959 + 19683z`: buyer `7029616402 + 23219011584z`. -/
def route11r5959 : Chain :=
  ⟨⟨7029616402, 23219011584⟩, 17,
    [⟨⟨4165698610, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨4388554162, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨731426068, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨91428274, 301989888⟩, true, 25, 25⟩,
     ⟨⟨5851406548, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r5959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7029616402 23219011584 :=
  path (face J) hinv route11r5959 (by decide +kernel)

/-- Row (2,11), `t = 6128 + 19683z`: buyer `7228976914 + 23219011584z`. -/
def route11r6128 : Chain :=
  ⟨⟨7228976914, 23219011584⟩, 17,
    [⟨⟨602414740, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨752169115, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1606439314, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r6128_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7228976914 23219011584 :=
  path (face J) hinv route11r6128 (by decide +kernel)

/-- Row (2,11), `t = 6143 + 19683z`: buyer `7246671634 + 23219011584z`. -/
def route11r6143 : Chain :=
  ⟨⟨7246671634, 23219011584⟩, 17,
    [⟨⟨6032081899, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r6143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7246671634 23219011584 :=
  path (face J) hinv route11r6143 (by decide +kernel)

/-- Row (2,11), `t = 6198 + 19683z`: buyer `7311552274 + 23219011584z`. -/
def route11r6198 : Chain :=
  ⟨⟨7311552274, 23219011584⟩, 17,
    [⟨⟨760761010, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2282283028, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1624789387, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3423424555, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5777028955, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r6198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7311552274 23219011584 :=
  path (face J) hinv route11r6198 (by decide +kernel)

/-- Row (2,11), `t = 6258 + 19683z`: buyer `7382331154 + 23219011584z`. -/
def route11r6258 : Chain :=
  ⟨⟨7382331154, 23219011584⟩, 17,
    [⟨⟨1536250987, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨364559563, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨162026443, 509607936⟩, false, 21, 21⟩,
     ⟨⟨6913129492, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r6258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7382331154 23219011584 :=
  path (face J) hinv route11r6258 (by decide +kernel)

/-- Row (2,11), `t = 6275 + 19683z`: buyer `7402385170 + 23219011584z`. -/
def route11r6275 : Chain :=
  ⟨⟨7402385170, 23219011584⟩, 17,
    [⟨⟨6579897931, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3080848411, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r6275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7402385170 23219011584 :=
  path (face J) hinv route11r6275 (by decide +kernel)

/-- Row (2,11), `t = 6378 + 19683z`: buyer `7523888914 + 23219011584z`. -/
def route11r6378 : Chain :=
  ⟨⟨7523888914, 23219011584⟩, 17,
    [⟨⟨6262835698, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1981600372, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r6378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7523888914 23219011584 :=
  path (face J) hinv route11r6378 (by decide +kernel)

/-- Row (2,11), `t = 6416 + 19683z`: buyer `7568715538 + 23219011584z`. -/
def route11r6416 : Chain :=
  ⟨⟨7568715538, 23219011584⟩, 17,
    [⟨⟨3150074548, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨393759307, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1681936786, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r6416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7568715538 23219011584 :=
  path (face J) hinv route11r6416 (by decide +kernel)

/-- Row (2,11), `t = 6505 + 19683z`: buyer `7673704210 + 23219011584z`. -/
def route11r6505 : Chain :=
  ⟨⟨7673704210, 23219011584⟩, 17,
    [⟨⟨1197663931, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨56140498, 169869312⟩, true, 21, 21⟩,
     ⟨⟨6387541012, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r6505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7673704210 23219011584 :=
  path (face J) hinv route11r6505 (by decide +kernel)

/-- Row (2,11), `t = 6567 + 19683z`: buyer `7746842386 + 23219011584z`. -/
def route11r6567 : Chain :=
  ⟨⟨7746842386, 23219011584⟩, 17,
    [⟨⟨604539442, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨2040320692, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨806052628, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨35865010, 107495424⟩, false, 14, 14⟩,
     ⟨⟨6448420747, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r6567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7746842386 23219011584 :=
  path (face J) hinv route11r6567 (by decide +kernel)

/-- Row (2,11), `t = 6575 + 19683z`: buyer `7756279570 + 23219011584z`. -/
def route11r6575 : Chain :=
  ⟨⟨7756279570, 23219011584⟩, 17,
    [⟨⟨646356628, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨766052299, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨6456276235, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3228138100, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r6575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7756279570 23219011584 :=
  path (face J) hinv route11r6575 (by decide +kernel)

/-- Row (2,11), `t = 6628 + 19683z`: buyer `7818800914 + 23219011584z`. -/
def route11r6628 : Chain :=
  ⟨⟨7818800914, 23219011584⟩, 17,
    [⟨⟨1372848436, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨101692459, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2059272667, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨6508318555, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r6628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7818800914 23219011584 :=
  path (face J) hinv route11r6628 (by decide +kernel)

/-- Row (2,11), `t = 6630 + 19683z`: buyer `7821160210 + 23219011584z`. -/
def route11r6630 : Chain :=
  ⟨⟨7821160210, 23219011584⟩, 17,
    [⟨⟨3662033842, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1544920651, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1831016980, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨6510282418, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r6630_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7821160210 23219011584 :=
  path (face J) hinv route11r6630 (by decide +kernel)

/-- Row (2,11), `t = 6643 + 19683z`: buyer `7836495634 + 23219011584z`. -/
def route11r6643 : Chain :=
  ⟨⟨7836495634, 23219011584⟩, 17,
    [⟨⟨4892285611, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨611535700, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨3185074, 9437184⟩, false, 20, 20⟩,
     ⟨⟨3095899723, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨3261523762, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r6643_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7836495634 23219011584 :=
  path (face J) hinv route11r6643 (by decide +kernel)

/-- Row (2,11), `t = 6659 + 19683z`: buyer `7855370002 + 23219011584z`. -/
def route11r6659 : Chain :=
  ⟨⟨7855370002, 23219011584⟩, 17,
    [⟨⟨6538758427, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1745637778, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r6659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7855370002 23219011584 :=
  path (face J) hinv route11r6659 (by decide +kernel)

/-- Row (2,11), `t = 6687 + 19683z`: buyer `7888400146 + 23219011584z`. -/
def route11r6687 : Chain :=
  ⟨⟨7888400146, 23219011584⟩, 17,
    [⟨⟨3283126228, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6566252500, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r6687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7888400146 23219011584 :=
  path (face J) hinv route11r6687 (by decide +kernel)

/-- Row (2,11), `t = 6869 + 19683z`: buyer `8103096082 + 23219011584z`. -/
def route11r6869 : Chain :=
  ⟨⟨8103096082, 23219011584⟩, 17,
    [⟨⟨5058722962, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1200458683, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨266768596, 764411904⟩, true, 20, 20⟩,
     ⟨⟨6744963988, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r6869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8103096082 23219011584 :=
  path (face J) hinv route11r6869 (by decide +kernel)

/-- Row (2,11), `t = 6874 + 19683z`: buyer `8108994322 + 23219011584z`. -/
def route11r6874 : Chain :=
  ⟨⟨8108994322, 23219011584⟩, 17,
    [⟨⟨5695205851, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5062405195, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1687468411, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r6874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8108994322 23219011584 :=
  path (face J) hinv route11r6874 (by decide +kernel)

/-- Row (2,11), `t = 6884 + 19683z`: buyer `8120790802 + 23219011584z`. -/
def route11r6884 : Chain :=
  ⟨⟨8120790802, 23219011584⟩, 17,
    [⟨⟨676732564, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1353465163, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨3379846546, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1901163691, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨422480818, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2534884948, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨1804620178, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r6884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8120790802 23219011584 :=
  path (face J) hinv route11r6884 (by decide +kernel)

/-- Row (2,11), `t = 6960 + 19683z`: buyer `8210444050 + 23219011584z`. -/
def route11r6960 : Chain :=
  ⟨⟨8210444050, 23219011584⟩, 17,
    [⟨⟨3243632203, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2562869908, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6834319732, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r6960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8210444050 23219011584 :=
  path (face J) hinv route11r6960 (by decide +kernel)

/-- Row (2,11), `t = 7051 + 19683z`: buyer `8317792018 + 23219011584z`. -/
def route11r7051 : Chain :=
  ⟨⟨8317792018, 23219011584⟩, 17,
    [⟨⟨3461837716, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5192757010, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1095347179, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2772597547, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨6923675476, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r7051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8317792018 23219011584 :=
  path (face J) hinv route11r7051 (by decide +kernel)

/-- Row (2,11), `t = 7063 + 19683z`: buyer `8331947794 + 23219011584z`. -/
def route11r7063 : Chain :=
  ⟨⟨8331947794, 23219011584⟩, 17,
    [⟨⟨6583267387, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3467729323, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r7063_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8331947794 23219011584 :=
  path (face J) hinv route11r7063 (by decide +kernel)

/-- Row (2,11), `t = 7107 + 19683z`: buyer `8383852306 + 23219011584z`. -/
def route11r7107 : Chain :=
  ⟨⟨8383852306, 23219011584⟩, 17,
    [⟨⟨6978663595, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨38814130, 107495424⟩, false, 14, 14⟩,
     ⟨⟨3312139186, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2208092788, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r7107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8383852306 23219011584 :=
  path (face J) hinv route11r7107 (by decide +kernel)

/-- Row (2,11), `t = 7170 + 19683z`: buyer `8458170130 + 23219011584z`. -/
def route11r7170 : Chain :=
  ⟨⟨8458170130, 23219011584⟩, 17,
    [⟨⟨5940443179, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1879593355, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨7040525275, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6682998619, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r7170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8458170130 23219011584 :=
  path (face J) hinv route11r7170 (by decide +kernel)

/-- Row (2,11), `t = 7176 + 19683z`: buyer `8465248018 + 23219011584z`. -/
def route11r7176 : Chain :=
  ⟨⟨8465248018, 23219011584⟩, 17,
    [⟨⟨836073874, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨7046416882, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r7176_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8465248018 23219011584 :=
  path (face J) hinv route11r7176 (by decide +kernel)

/-- Row (2,11), `t = 7307 + 19683z`: buyer `8619781906 + 23219011584z`. -/
def route11r7307 : Chain :=
  ⟨⟨8619781906, 23219011584⟩, 17,
    [⟨⟨2690643691, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3587524939, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1915507090, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r7307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8619781906 23219011584 :=
  path (face J) hinv route11r7307 (by decide +kernel)

/-- Row (2,11), `t = 7324 + 19683z`: buyer `8639835922 + 23219011584z`. -/
def route11r7324 : Chain :=
  ⟨⟨8639835922, 23219011584⟩, 17,
    [⟨⟨7289861554, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨7191742699, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨31604338, 84934656⟩, true, 20, 20⟩,
     ⟨⟨1517008276, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2159959051, 5804752896⟩, true, 15, 15⟩,
     ⟨⟨2696903515, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r7324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8639835922 23219011584 :=
  path (face J) hinv route11r7324 (by decide +kernel)

/-- Row (2,11), `t = 7356 + 19683z`: buyer `8677584658 + 23219011584z`. -/
def route11r7356 : Chain :=
  ⟨⟨8677584658, 23219011584⟩, 17,
    [⟨⟨3047272507, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨406761778, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨761818123, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨35710219, 95551488⟩, true, 17, 17⟩,
     ⟨⟨7223164507, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r7356_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8677584658 23219011584 :=
  path (face J) hinv route11r7356 (by decide +kernel)

/-- Row (2,11), `t = 7458 + 19683z`: buyer `8797908754 + 23219011584z`. -/
def route11r7458 : Chain :=
  ⟨⟨8797908754, 23219011584⟩, 17,
    [⟨⟨7423235506, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨514921042, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨3661660747, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r7458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8797908754 23219011584 :=
  path (face J) hinv route11r7458 (by decide +kernel)

/-- Row (2,11), `t = 7496 + 19683z`: buyer `8842735378 + 23219011584z`. -/
def route11r7496 : Chain :=
  ⟨⟨8842735378, 23219011584⟩, 17,
    [⟨⟨736894612, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨5520476116, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨7360634827, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨582237739, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨3105267931, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1965052306, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r7496_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8842735378 23219011584 :=
  path (face J) hinv route11r7496 (by decide +kernel)

/-- Row (2,11), `t = 7503 + 19683z`: buyer `8850992914 + 23219011584z`. -/
def route11r7503 : Chain :=
  ⟨⟨8850992914, 23219011584⟩, 17,
    [⟨⟨920938546, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4144223476, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r7503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8850992914 23219011584 :=
  path (face J) hinv route11r7503 (by decide +kernel)

/-- Row (2,11), `t = 7505 + 19683z`: buyer `8853352210 + 23219011584z`. -/
def route11r7505 : Chain :=
  ⟨⟨8853352210, 23219011584⟩, 17,
    [⟨⟨737779348, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨7369472395, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨3108996235, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨690888043, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨48578059, 127401984⟩, false, 19, 19⟩,
     ⟨⟨1967411602, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r7505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8853352210 23219011584 :=
  path (face J) hinv route11r7505 (by decide +kernel)

/-- Row (2,11), `t = 7540 + 19683z`: buyer `8894639890 + 23219011584z`. -/
def route11r7540 : Chain :=
  ⟨⟨8894639890, 23219011584⟩, 17,
    [⟨⟨4685242411, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1850959963, 4831838208⟩, true, 29, 29⟩], 17⟩

theorem row11r7540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8894639890 23219011584 :=
  path (face J) hinv route11r7540 (by decide +kernel)

/-- Row (2,11), `t = 7557 + 19683z`: buyer `8914693906 + 23219011584z`. -/
def route11r7557 : Chain :=
  ⟨⟨8914693906, 23219011584⟩, 17,
    [⟨⟨927566578, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4174049611, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨220115899, 573308928⟩, false, 18, 18⟩,
     ⟨⟨8348099275, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r7557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8914693906 23219011584 :=
  path (face J) hinv route11r7557 (by decide +kernel)

/-- Row (2,11), `t = 7577 + 19683z`: buyer `8938286866 + 23219011584z`. -/
def route11r7577 : Chain :=
  ⟨⟨8938286866, 23219011584⟩, 17,
    [⟨⟨744857236, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨3720085714, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7945144084, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1569411019, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨8728795, 22674816⟩, true, 7, 7⟩,
     ⟨⟨1986285970, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r7577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8938286866 23219011584 :=
  path (face J) hinv route11r7577 (by decide +kernel)

/-- Row (2,11), `t = 7720 + 19683z`: buyer `9106976530 + 23219011584z`. -/
def route11r7720 : Chain :=
  ⟨⟨9106976530, 23219011584⟩, 17,
    [⟨⟨4797090514, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨236893330, 603979776⟩, true, 26, 26⟩,
     ⟨⟨7580587483, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r7720_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9106976530 23219011584 :=
  path (face J) hinv route11r7720 (by decide +kernel)

/-- Row (2,11), `t = 7818 + 19683z`: buyer `9222582034 + 23219011584z`. -/
def route11r7818 : Chain :=
  ⟨⟨9222582034, 23219011584⟩, 17,
    [⟨⟨2159104699, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨2049462667, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3838408363, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7286978395, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r7818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9222582034 23219011584 :=
  path (face J) hinv route11r7818 (by decide +kernel)

/-- Row (2,11), `t = 7899 + 19683z`: buyer `9318133522 + 23219011584z`. -/
def route11r7899 : Chain :=
  ⟨⟨9318133522, 23219011584⟩, 17,
    [⟨⟨6544422955, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3878176555, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7756353172, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7362475867, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r7899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9318133522 23219011584 :=
  path (face J) hinv route11r7899 (by decide +kernel)

/-- Row (2,11), `t = 7902 + 19683z`: buyer `9321672466 + 23219011584z`. -/
def route11r7902 : Chain :=
  ⟨⟨9321672466, 23219011584⟩, 17,
    [⟨⟨7759298971, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r7902_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9321672466 23219011584 :=
  path (face J) hinv route11r7902 (by decide +kernel)

/-- Row (2,11), `t = 8004 + 19683z`: buyer `9441996562 + 23219011584z`. -/
def route11r8004 : Chain :=
  ⟨⟨9441996562, 23219011584⟩, 17,
    [⟨⟨8841887956, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2732059, 6718464⟩, false, 10, 10⟩,
     ⟨⟨3929727979, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r8004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9441996562 23219011584 :=
  path (face J) hinv route11r8004 (by decide +kernel)

/-- Row (2,11), `t = 8084 + 19683z`: buyer `9536368402 + 23219011584z`. -/
def route11r8084 : Chain :=
  ⟨⟨9536368402, 23219011584⟩, 17,
    [⟨⟨7938010459, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r8084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9536368402 23219011584 :=
  path (face J) hinv route11r8084 (by decide +kernel)

/-- Row (2,11), `t = 8125 + 19683z`: buyer `9584733970 + 23219011584z`. -/
def route11r8125 : Chain :=
  ⟨⟨9584733970, 23219011584⟩, 17,
    [⟨⟨2524374379, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2991850930, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨498641851, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨946640395, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1994567410, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r8125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9584733970 23219011584 :=
  path (face J) hinv route11r8125 (by decide +kernel)

/-- Row (2,11), `t = 8234 + 19683z`: buyer `9713315602 + 23219011584z`. -/
def route11r8234 : Chain :=
  ⟨⟨9713315602, 23219011584⟩, 17,
    [⟨⟨809442964, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1010662516, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4547981332, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2158514578, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r8234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9713315602 23219011584 :=
  path (face J) hinv route11r8234 (by decide +kernel)

/-- Row (2,11), `t = 8266 + 19683z`: buyer `9751064338 + 23219011584z`. -/
def route11r8266 : Chain :=
  ⟨⟨9751064338, 23219011584⟩, 17,
    [⟨⟨8116721947, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r8266_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9751064338 23219011584 :=
  path (face J) hinv route11r8266 (by decide +kernel)

/-- Row (2,11), `t = 8277 + 19683z`: buyer `9764040466 + 23219011584z`. -/
def route11r8277 : Chain :=
  ⟨⟨9764040466, 23219011584⟩, 17,
    [⟨⟨5143198267, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4063761595, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r8277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9764040466 23219011584 :=
  path (face J) hinv route11r8277 (by decide +kernel)

/-- Row (2,11), `t = 8281 + 19683z`: buyer `9768759058 + 23219011584z`. -/
def route11r8281 : Chain :=
  ⟨⟨9768759058, 23219011584⟩, 17,
    [⟨⟨5788894258, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1016431282, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1447223572, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨4065725458, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r8281_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9768759058 23219011584 :=
  path (face J) hinv route11r8281 (by decide +kernel)

/-- Row (2,11), `t = 8368 + 19683z`: buyer `9871388434 + 23219011584z`. -/
def route11r8368 : Chain :=
  ⟨⟨9871388434, 23219011584⟩, 17,
    [⟨⟨2599871851, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨4108439467, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r8368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9871388434 23219011584 :=
  path (face J) hinv route11r8368 (by decide +kernel)

/-- Row (2,11), `t = 8385 + 19683z`: buyer `9891442450 + 23219011584z`. -/
def route11r8385 : Chain :=
  ⟨⟨9891442450, 23219011584⟩, 17,
    [⟨⟨8345904562, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨8233571755, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4631384107, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2198098315, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨183174859, 429981696⟩, true, 16, 16⟩,
     ⟨⟨1543794706, 3623878656⟩, false, 27, 27⟩], 17⟩

theorem row11r8385_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9891442450 23219011584 :=
  path (face J) hinv route11r8385 (by decide +kernel)

/-- Row (2,11), `t = 8569 + 19683z`: buyer `10108497682 + 23219011584z`. -/
def route11r8569 : Chain :=
  ⟨⟨10108497682, 23219011584⟩, 17,
    [⟨⟨8529044914, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨3549760498, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8414247115, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r8569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10108497682 23219011584 :=
  path (face J) hinv route11r8569 (by decide +kernel)

/-- Row (2,11), `t = 8593 + 19683z`: buyer `10136809234 + 23219011584z`. -/
def route11r8593 : Chain :=
  ⟨⟨10136809234, 23219011584⟩, 17,
    [⟨⟨8552932786, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2109453364, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨37080235, 84934656⟩, false, 20, 20⟩,
     ⟨⟨5339553940, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨3164180050, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r8593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10136809234 23219011584 :=
  path (face J) hinv route11r8593 (by decide +kernel)

/-- Row (2,11), `t = 8603 + 19683z`: buyer `10148605714 + 23219011584z`. -/
def route11r8603 : Chain :=
  ⟨⟨10148605714, 23219011584⟩, 17,
    [⟨⟨845717140, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1055954098, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6335724466, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2255245714, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r8603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10148605714 23219011584 :=
  path (face J) hinv route11r8603 (by decide +kernel)

/-- Row (2,11), `t = 8728 + 19683z`: buyer `10296061714 + 23219011584z`. -/
def route11r8728 : Chain :=
  ⟨⟨10296061714, 23219011584⟩, 17,
    [⟨⟨8687302066, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2711719954, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2410417675, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨120656980, 272097792⟩, false, 9, 9⟩,
     ⟨⟨338965012, 764411904⟩, true, 20, 20⟩,
     ⟨⟨4285187092, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r8728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10296061714 23219011584 :=
  path (face J) hinv route11r8728 (by decide +kernel)

/-- Row (2,11), `t = 8868 + 19683z`: buyer `10461212434 + 23219011584z`. -/
def route11r8868 : Chain :=
  ⟨⟨10461212434, 23219011584⟩, 17,
    [⟨⟨2176961131, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨581178475, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨4353922315, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2176961140, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r8868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10461212434 23219011584 :=
  path (face J) hinv route11r8868 (by decide +kernel)

/-- Row (2,11), `t = 8995 + 19683z`: buyer `10611027730 + 23219011584z`. -/
def route11r8995 : Chain :=
  ⟨⟨10611027730, 23219011584⟩, 17,
    [⟨⟨8953054642, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨6624412363, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4416274900, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6624412372, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r8995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10611027730 23219011584 :=
  path (face J) hinv route11r8995 (by decide +kernel)

/-- Row (2,11), `t = 9024 + 19683z`: buyer `10645237522 + 23219011584z`. -/
def route11r9024 : Chain :=
  ⟨⟨10645237522, 23219011584⟩, 17,
    [⟨⟨3738245275, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨49283506, 107495424⟩, true, 14, 14⟩,
     ⟨⟨1246081771, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨8861025835, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10645237522 23219011584 :=
  path (face J) hinv route11r9024 (by decide +kernel)

/-- Row (2,11), `t = 9051 + 19683z`: buyer `10677088018 + 23219011584z`. -/
def route11r9051 : Chain :=
  ⟨⟨10677088018, 23219011584⟩, 17,
    [⟨⟨9008793010, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨8887537972, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2812072564, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r9051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10677088018 23219011584 :=
  path (face J) hinv route11r9051 (by decide +kernel)

/-- Row (2,11), `t = 9061 + 19683z`: buyer `10688884498 + 23219011584z`. -/
def route11r9061 : Chain :=
  ⟨⟨10688884498, 23219011584⟩, 17,
    [⟨⟨6673017970, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨8897357323, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4448678644, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1668254491, 3623878656⟩, true, 27, 27⟩], 17⟩

theorem row11r9061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10688884498 23219011584 :=
  path (face J) hinv route11r9061 (by decide +kernel)

/-- Row (2,11), `t = 9206 + 19683z`: buyer `10859933458 + 23219011584z`. -/
def route11r9206 : Chain :=
  ⟨⟨10859933458, 23219011584⟩, 17,
    [⟨⟨904994452, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨2259934363, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨7627278475, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨9653274388, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨423737650, 905969664⟩, false, 25, 25⟩,
     ⟨⟨2413318546, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r9206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10859933458 23219011584 :=
  path (face J) hinv route11r9206 (by decide +kernel)

/-- Row (2,11), `t = 9232 + 19683z`: buyer `10890604306 + 23219011584z`. -/
def route11r9232 : Chain :=
  ⟨⟨10890604306, 23219011584⟩, 17,
    [⟨⟨9188947378, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨10198425970, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨53116795, 113246208⟩, false, 22, 22⟩,
     ⟨⟨283289563, 603979776⟩, false, 26, 26⟩,
     ⟨⟨2266316884, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r9232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10890604306 23219011584 :=
  path (face J) hinv route11r9232 (by decide +kernel)

/-- Row (2,11), `t = 9287 + 19683z`: buyer `10955484946 + 23219011584z`. -/
def route11r9287 : Chain :=
  ⟨⟨10955484946, 23219011584⟩, 17,
    [⟨⟨9119273707, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨6839455348, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨961798411, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨1282397716, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2434552210, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r9287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10955484946 23219011584 :=
  path (face J) hinv route11r9287 (by decide +kernel)

/-- Row (2,11), `t = 9318 + 19683z`: buyer `10992054034 + 23219011584z`. -/
def route11r9318 : Chain :=
  ⟨⟨10992054034, 23219011584⟩, 17,
    [⟨⟨9149713588, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4574856340, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3860035435, 8153726976⟩, false, 25, 25⟩], 17⟩

theorem row11r9318_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10992054034 23219011584 :=
  path (face J) hinv route11r9318 (by decide +kernel)

/-- Row (2,11), `t = 9388 + 19683z`: buyer `11074629394 + 23219011584z`. -/
def route11r9388 : Chain :=
  ⟨⟨11074629394, 23219011584⟩, 17,
    [⟨⟨9218448811, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11074629394 23219011584 :=
  path (face J) hinv route11r9388 (by decide +kernel)

/-- Row (2,11), `t = 9494 + 19683z`: buyer `11199672082 + 23219011584z`. -/
def route11r9494 : Chain :=
  ⟨⟨11199672082, 23219011584⟩, 17,
    [⟨⟨933306004, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1866612043, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨9449723467, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨4661266834, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨147651931, 306110016⟩, false, 6, 6⟩,
     ⟨⟨3932943931, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨2488816018, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r9494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11199672082 23219011584 :=
  path (face J) hinv route11r9494 (by decide +kernel)

/-- Row (2,11), `t = 9568 + 19683z`: buyer `11286966034 + 23219011584z`. -/
def route11r9568 : Chain :=
  ⟨⟨11286966034, 23219011584⟩, 17,
    [⟨⟨2229524155, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨495449812, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨9395196436, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11286966034 23219011584 :=
  path (face J) hinv route11r9568 (by decide +kernel)

/-- Row (2,11), `t = 9596 + 19683z`: buyer `11319996178 + 23219011584z`. -/
def route11r9596 : Chain :=
  ⟨⟨11319996178, 23219011584⟩, 17,
    [⟨⟨5031109396, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨41408308, 84934656⟩, true, 20, 20⟩,
     ⟨⟨2355672628, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r9596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11319996178 23219011584 :=
  path (face J) hinv route11r9596 (by decide +kernel)

/-- Row (2,11), `t = 9661 + 19683z`: buyer `11396673298 + 23219011584z`. -/
def route11r9661 : Chain :=
  ⟨⟨11396673298, 23219011584⟩, 17,
    [⟨⟨2251194715, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4743258004, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9486516043, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11396673298 23219011584 :=
  path (face J) hinv route11r9661 (by decide +kernel)

/-- Row (2,11), `t = 9780 + 19683z`: buyer `11537051410 + 23219011584z`. -/
def route11r9780 : Chain :=
  ⟨⟨11537051410, 23219011584⟩, 17,
    [⟨⟨9734387122, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨9603365851, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1139461867, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨4557847474, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1800631099, 3623878656⟩, false, 27, 27⟩], 17⟩

theorem row11r9780_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11537051410 23219011584 :=
  path (face J) hinv route11r9780 (by decide +kernel)

/-- Row (2,11), `t = 9820 + 19683z`: buyer `11584237330 + 23219011584z`. -/
def route11r9820 : Chain :=
  ⟨⟨11584237330, 23219011584⟩, 17,
    [⟨⟨3615991156, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4821321547, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2033995051, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1016997652, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨4821321556, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r9820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11584237330 23219011584 :=
  path (face J) hinv route11r9820 (by decide +kernel)

/-- Row (2,11), `t = 9934 + 19683z`: buyer `11718717202 + 23219011584z`. -/
def route11r9934 : Chain :=
  ⟨⟨11718717202, 23219011584⟩, 17,
    [⟨⟨9754583275, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r9934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11718717202 23219011584 :=
  path (face J) hinv route11r9934 (by decide +kernel)

/-- Row (2,11), `t = 9937 + 19683z`: buyer `11722256146 + 23219011584z`. -/
def route11r9937 : Chain :=
  ⟨⟨11722256146, 23219011584⟩, 17,
    [⟨⟨2439382258, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨36179803, 71663616⟩, true, 15, 15⟩,
     ⟨⟨4878764722, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨609845554, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨2439382267, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r9937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11722256146 23219011584 :=
  path (face J) hinv route11r9937 (by decide +kernel)

/-- Row (2,11), `t = 9958 + 19683z`: buyer `11747028754 + 23219011584z`. -/
def route11r9958 : Chain :=
  ⟨⟨11747028754, 23219011584⟩, 17,
    [⟨⟨9911555506, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨7333612210, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨8250313771, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨4889074834, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨171881515, 339738624⟩, true, 22, 22⟩,
     ⟨⟨7333612219, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r9958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11747028754 23219011584 :=
  path (face J) hinv route11r9958 (by decide +kernel)

/-- Row (2,11), `t = 10002 + 19683z`: buyer `11798933266 + 23219011584z`. -/
def route11r10002 : Chain :=
  ⟨⟨11798933266, 23219011584⟩, 17,
    [⟨⟨6215075956, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4977675028, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7865955595, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨4910677300, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r10002_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11798933266 23219011584 :=
  path (face J) hinv route11r10002 (by decide +kernel)

/-- Row (2,11), `t = 10016 + 19683z`: buyer `11815448338 + 23219011584z`. -/
def route11r10016 : Chain :=
  ⟨⟨11815448338, 23219011584⟩, 17,
    [⟨⟨984620692, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1229387707, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨875218420, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨5532244786, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3500873659, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2625655186, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r10016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11815448338 23219011584 :=
  path (face J) hinv route11r10016 (by decide +kernel)

/-- Row (2,11), `t = 10030 + 19683z`: buyer `11831963410 + 23219011584z`. -/
def route11r10030 : Chain :=
  ⟨⟨11831963410, 23219011584⟩, 17,
    [⟨⟨3505766923, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨1846659115, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1846659124, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2462212171, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2769988690, 5435817984⟩, false, 26, 26⟩], 17⟩

theorem row11r10030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11831963410 23219011584 :=
  path (face J) hinv route11r10030 (by decide +kernel)

/-- Row (2,11), `t = 10066 + 19683z`: buyer `11874430738 + 23219011584z`. -/
def route11r10066 : Chain :=
  ⟨⟨11874430738, 23219011584⟩, 17,
    [⟨⟨2345566555, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1853287156, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨8339791636, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨4942099099, 9663676416⟩, true, 30, 30⟩], 17⟩

theorem row11r10066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11874430738 23219011584 :=
  path (face J) hinv route11r10066 (by decide +kernel)

/-- Row (2,11), `t = 10101 + 19683z`: buyer `11915718418 + 23219011584z`. -/
def route11r10101 : Chain :=
  ⟨⟨11915718418, 23219011584⟩, 17,
    [⟨⟨4959282898, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨261524683, 509607936⟩, true, 21, 21⟩,
     ⟨⟨619910290, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨5579193259, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r10101_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11915718418 23219011584 :=
  path (face J) hinv route11r10101 (by decide +kernel)

/-- Row (2,11), `t = 10180 + 19683z`: buyer `12008910610 + 23219011584z`. -/
def route11r10180 : Chain :=
  ⟨⟨12008910610, 23219011584⟩, 17,
    [⟨⟨4998069163, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨37064539, 71663616⟩, true, 15, 15⟩,
     ⟨⟨937137970, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨7497103771, 14495514624⟩, true, 29, 29⟩], 17⟩

theorem row11r10180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12008910610 23219011584 :=
  path (face J) hinv route11r10180 (by decide +kernel)

/-- Row (2,11), `t = 10237 + 19683z`: buyer `12076150546 + 23219011584z`. -/
def route11r10237 : Chain :=
  ⟨⟨12076150546, 23219011584⟩, 17,
    [⟨⟨10189252018, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨1256513554, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1884770164, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨7539080626, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨10052108443, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r10237_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12076150546 23219011584 :=
  path (face J) hinv route11r10237 (by decide +kernel)

/-- Row (2,11), `t = 10301 + 19683z`: buyer `12151648018 + 23219011584z`. -/
def route11r10301 : Chain :=
  ⟨⟨12151648018, 23219011584⟩, 17,
    [⟨⟨10252953010, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2844830260, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨10114952050, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4267245394, 8153726976⟩, false, 25, 25⟩], 17⟩

theorem row11r10301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12151648018 23219011584 :=
  path (face J) hinv route11r10301 (by decide +kernel)

/-- Row (2,11), `t = 10387 + 19683z`: buyer `12253097746 + 23219011584z`. -/
def route11r10387 : Chain :=
  ⟨⟨12253097746, 23219011584⟩, 17,
    [⟨⟨1434290356, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨7649548660, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨4840730002, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨10199398132, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r10387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12253097746 23219011584 :=
  path (face J) hinv route11r10387 (by decide +kernel)

/-- Row (2,11), `t = 10412 + 19683z`: buyer `12282588946 + 23219011584z`. -/
def route11r10412 : Chain :=
  ⟨⟨12282588946, 23219011584⟩, 17,
    [⟨⟨1023549076, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨5111973172, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨575746354, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨3454478155, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨11501939764, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨239623723, 452984832⟩, false, 24, 24⟩,
     ⟨⟨2729464210, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r10412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12282588946 23219011584 :=
  path (face J) hinv route11r10412 (by decide +kernel)

/-- Row (2,11), `t = 10465 + 19683z`: buyer `12345110290 + 23219011584z`. -/
def route11r10465 : Chain :=
  ⟨⟨12345110290, 23219011584⟩, 17,
    [⟨⟨9754161211, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1926747892, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨642249298, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r10465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12345110290 23219011584 :=
  path (face J) hinv route11r10465 (by decide +kernel)

/-- Row (2,11), `t = 10603 + 19683z`: buyer `12507901714 + 23219011584z`. -/
def route11r10603 : Chain :=
  ⟨⟨12507901714, 23219011584⟩, 17,
    [⟨⟨7412089906, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨650718379, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1853022484, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨10411495282, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r10603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12507901714 23219011584 :=
  path (face J) hinv route11r10603 (by decide +kernel)

/-- Row (2,11), `t = 10730 + 19683z`: buyer `12657717010 + 23219011584z`. -/
def route11r10730 : Chain :=
  ⟨⟨12657717010, 23219011584⟩, 17,
    [⟨⟨5625651988, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨2222479828, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨5268100276, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r10730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12657717010 23219011584 :=
  path (face J) hinv route11r10730 (by decide +kernel)

/-- Row (2,11), `t = 10751 + 19683z`: buyer `12682489618 + 23219011584z`. -/
def route11r10751 : Chain :=
  ⟨⟨12682489618, 23219011584⟩, 17,
    [⟨⟨1056874132, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨3757774708, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨1003204747, 1836660096⟩, true, 7, 7⟩,
     ⟨⟨1409165515, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨10556821108, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r10751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12682489618 23219011584 :=
  path (face J) hinv route11r10751 (by decide +kernel)

/-- Row (2,11), `t = 10776 + 19683z`: buyer `12711980818 + 23219011584z`. -/
def route11r10776 : Chain :=
  ⟨⟨12711980818, 23219011584⟩, 17,
    [⟨⟨10581369355, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1488005083, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨992003275, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨4464015211, 8153726976⟩, false, 25, 25⟩], 17⟩

theorem row11r10776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12711980818 23219011584 :=
  path (face J) hinv route11r10776 (by decide +kernel)

/-- Row (2,11), `t = 10777 + 19683z`: buyer `12713160466 + 23219011584z`. -/
def route11r10777 : Chain :=
  ⟨⟨12713160466, 23219011584⟩, 17,
    [⟨⟨2645587819, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨992095435, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨11905145236, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r10777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12713160466 23219011584 :=
  path (face J) hinv route11r10777 (by decide +kernel)

/-- Row (2,11), `t = 10783 + 19683z`: buyer `12720238354 + 23219011584z`. -/
def route11r10783 : Chain :=
  ⟨⟨12720238354, 23219011584⟩, 17,
    [⟨⟨2512639666, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨10588242907, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r10783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12720238354 23219011584 :=
  path (face J) hinv route11r10783 (by decide +kernel)

/-- Row (2,11), `t = 10798 + 19683z`: buyer `12737933074 + 23219011584z`. -/
def route11r10798 : Chain :=
  ⟨⟨12737933074, 23219011584⟩, 17,
    [⟨⟨3354846571, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1325371483, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1258067467, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨5301485938, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r10798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12737933074 23219011584 :=
  path (face J) hinv route11r10798 (by decide +kernel)

/-- Row (2,11), `t = 10842 + 19683z`: buyer `12789837586 + 23219011584z`. -/
def route11r10842 : Chain :=
  ⟨⟨12789837586, 23219011584⟩, 17,
    [⟨⟨631596916, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨7984633492, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨10646176852, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r10842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12789837586 23219011584 :=
  path (face J) hinv route11r10842 (by decide +kernel)

/-- Row (2,11), `t = 10933 + 19683z`: buyer `12897185554 + 23219011584z`. -/
def route11r10933 : Chain :=
  ⟨⟨12897185554, 23219011584⟩, 17,
    [⟨⟨10882000306, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨10735532587, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26537419, 47775744⟩, true, 16, 16⟩,
     ⟨⟨10735532596, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r10933_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12897185554 23219011584 :=
  path (face J) hinv route11r10933 (by decide +kernel)

/-- Row (2,11), `t = 11149 + 19683z`: buyer `13151989522 + 23219011584z`. -/
def route11r11149 : Chain :=
  ⟨⟨13151989522, 23219011584⟩, 17,
    [⟨⟨5195847691, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨616499506, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨1539510418, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨865974619, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨10947629746, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r11149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13151989522 23219011584 :=
  path (face J) hinv route11r11149 (by decide +kernel)

/-- Row (2,11), `t = 11158 + 19683z`: buyer `13162606354 + 23219011584z`. -/
def route11r11158 : Chain :=
  ⟨⟨13162606354, 23219011584⟩, 17,
    [⟨⟨11105949106, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨3466694674, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3081506068, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨5478233563, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r11158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13162606354 23219011584 :=
  path (face J) hinv route11r11158 (by decide +kernel)

/-- Row (2,11), `t = 11188 + 19683z`: buyer `13197995794 + 23219011584z`. -/
def route11r11188 : Chain :=
  ⟨⟨13197995794, 23219011584⟩, 17,
    [⟨⟨2607011515, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨2059860916, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨12359165716, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2746481266, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r11188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13197995794 23219011584 :=
  path (face J) hinv route11r11188 (by decide +kernel)

/-- Row (2,11), `t = 11206 + 19683z`: buyer `13219229458 + 23219011584z`. -/
def route11r11206 : Chain :=
  ⟨⟨13219229458, 23219011584⟩, 17,
    [⟨⟨5501799892, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨386845300, 679477248⟩, false, 23, 23⟩,
     ⟨⟨1547381170, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨11003599828, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r11206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13219229458 23219011584 :=
  path (face J) hinv route11r11206 (by decide +kernel)

/-- Row (2,11), `t = 11231 + 19683z`: buyer `13248720658 + 23219011584z`. -/
def route11r11231 : Chain :=
  ⟨⟨13248720658, 23219011584⟩, 17,
    [⟨⟨1104060052, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨11028148075, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2326249972, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨2944160146, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r11231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13248720658 23219011584 :=
  path (face J) hinv route11r11231 (by decide +kernel)

/-- Row (2,11), `t = 11238 + 19683z`: buyer `13256978194 + 23219011584z`. -/
def route11r11238 : Chain :=
  ⟨⟨13256978194, 23219011584⟩, 17,
    [⟨⟨11185575346, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨11035021618, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5237324722, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3491549812, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r11238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13256978194 23219011584 :=
  path (face J) hinv route11r11238 (by decide +kernel)

/-- Row (2,11), `t = 11258 + 19683z`: buyer `13280571154 + 23219011584z`. -/
def route11r11258 : Chain :=
  ⟨⟨13280571154, 23219011584⟩, 17,
    [⟨⟨1106714260, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨5527330228, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5527329940, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2951238034, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r11258_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13280571154 23219011584 :=
  path (face J) hinv route11r11258 (by decide +kernel)

/-- Row (2,11), `t = 11297 + 19683z`: buyer `13326577426 + 23219011584z`. -/
def route11r11297 : Chain :=
  ⟨⟨13326577426, 23219011584⟩, 17,
    [⟨⟨2079929170, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨11092955572, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r11297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13326577426 23219011584 :=
  path (face J) hinv route11r11297 (by decide +kernel)

/-- Row (2,11), `t = 11331 + 19683z`: buyer `13366685458 + 23219011584z`. -/
def route11r11331 : Chain :=
  ⟨⟨13366685458, 23219011584⟩, 17,
    [⟨⟨6343954228, 11019960576⟩, false, 8, 8⟩,
     ⟨⟨9387850411, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2781585307, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨86924539, 150994944⟩, true, 24, 24⟩,
     ⟨⟨11126341234, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r11331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13366685458 23219011584 :=
  path (face J) hinv route11r11331 (by decide +kernel)

/-- Row (2,11), `t = 11344 + 19683z`: buyer `13382020882 + 23219011584z`. -/
def route11r11344 : Chain :=
  ⟨⟨13382020882, 23219011584⟩, 17,
    [⟨⟨1762241428, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨587413810, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨5569553170, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r11344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13382020882 23219011584 :=
  path (face J) hinv route11r11344 (by decide +kernel)

/-- Row (2,11), `t = 11431 + 19683z`: buyer `13484650258 + 23219011584z`. -/
def route11r11431 : Chain :=
  ⟨⟨13484650258, 23219011584⟩, 17,
    [⟨⟨2663634619, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨5612267179, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r11431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13484650258 23219011584 :=
  path (face J) hinv route11r11431 (by decide +kernel)

/-- Row (2,11), `t = 11454 + 19683z`: buyer `13511782162 + 23219011584z`. -/
def route11r11454 : Chain :=
  ⟨⟨13511782162, 23219011584⟩, 17,
    [⟨⟨5623559371, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4217669515, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4217669524, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨8435339083, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r11454_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13511782162 23219011584 :=
  path (face J) hinv route11r11454 (by decide +kernel)

/-- Row (2,11), `t = 11474 + 19683z`: buyer `13535375122 + 23219011584z`. -/
def route11r11474 : Chain :=
  ⟨⟨13535375122, 23219011584⟩, 17,
    [⟨⟨2816689339, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨704172331, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1584387604, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨3007861138, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r11474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13535375122 23219011584 :=
  path (face J) hinv route11r11474 (by decide +kernel)

/-- Row (2,11), `t = 11505 + 19683z`: buyer `13571944210 + 23219011584z`. -/
def route11r11505 : Chain :=
  ⟨⟨13571944210, 23219011584⟩, 17,
    [⟨⟨11451327922, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨2824299316, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1191501298, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨4766005099, 8153726976⟩, false, 25, 25⟩], 17⟩

theorem row11r11505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13571944210 23219011584 :=
  path (face J) hinv route11r11505 (by decide +kernel)

/-- Row (2,11), `t = 11526 + 19683z`: buyer `13596716818 + 23219011584z`. -/
def route11r11526 : Chain :=
  ⟨⟨13596716818, 23219011584⟩, 17,
    [⟨⟨6366272500, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨637346098, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨4244181652, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨5658908914, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r11526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13596716818 23219011584 :=
  path (face J) hinv route11r11526 (by decide +kernel)

/-- Row (2,11), `t = 11541 + 19683z`: buyer `13614411538 + 23219011584z`. -/
def route11r11541 : Chain :=
  ⟨⟨13614411538, 23219011584⟩, 17,
    [⟨⟨4780918162, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2124852562, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨2689266475, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨11332546795, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r11541_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13614411538 23219011584 :=
  path (face J) hinv route11r11541 (by decide +kernel)

/-- Row (2,11), `t = 11724 + 19683z`: buyer `13830287122 + 23219011584z`. -/
def route11r11724 : Chain :=
  ⟨⟨13830287122, 23219011584⟩, 17,
    [⟨⟨11512240219, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨5463817138, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3642544756, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r11724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13830287122 23219011584 :=
  path (face J) hinv route11r11724 (by decide +kernel)

/-- Row (2,11), `t = 11787 + 19683z`: buyer `13904604946 + 23219011584z`. -/
def route11r11787 : Chain :=
  ⟨⟨13904604946, 23219011584⟩, 17,
    [⟨⟨5787050923, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3089912203, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨3255216148, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1085072050, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨10986354523, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r11787_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13904604946 23219011584 :=
  path (face J) hinv route11r11787 (by decide +kernel)

/-- Row (2,11), `t = 11875 + 19683z`: buyer `14008413970 + 23219011584z`. -/
def route11r11875 : Chain :=
  ⟨⟨14008413970, 23219011584⟩, 17,
    [⟨⟨11660511835, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r11875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14008413970 23219011584 :=
  path (face J) hinv route11r11875 (by decide +kernel)

/-- Row (2,11), `t = 11931 + 19683z`: buyer `14074474258 + 23219011584z`. -/
def route11r11931 : Chain :=
  ⟨⟨14074474258, 23219011584⟩, 17,
    [⟨⟨11715499954, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨22881835, 37748736⟩, false, 22, 22⟩,
     ⟨⟨274582027, 452984832⟩, false, 24, 24⟩,
     ⟨⟨13179937483, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r11931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14074474258 23219011584 :=
  path (face J) hinv route11r11931 (by decide +kernel)

/-- Row (2,11), `t = 11968 + 19683z`: buyer `14118121234 + 23219011584z`. -/
def route11r11968 : Chain :=
  ⟨⟨14118121234, 23219011584⟩, 17,
    [⟨⟨3305202580, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨367244731, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1468978930, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r11968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14118121234 23219011584 :=
  path (face J) hinv route11r11968 (by decide +kernel)

/-- Row (2,11), `t = 11977 + 19683z`: buyer `14128738066 + 23219011584z`. -/
def route11r11977 : Chain :=
  ⟨⟨14128738066, 23219011584⟩, 17,
    [⟨⟨9923064283, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4410250795, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4186292779, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨8820501643, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1435627, 2359296⟩, true, 18, 18⟩,
     ⟨⟨45940114, 75497472⟩, false, 23, 23⟩,
     ⟨⟨5880334411, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r11977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14128738066 23219011584 :=
  path (face J) hinv route11r11977 (by decide +kernel)

/-- Row (2,11), `t = 12178 + 19683z`: buyer `14365847314 + 23219011584z`. -/
def route11r12178 : Chain :=
  ⟨⟨14365847314, 23219011584⟩, 17,
    [⟨⟨8968527730, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨11958037012, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4484263636, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨14029147, 22674816⟩, true, 7, 7⟩,
     ⟨⟨11958037003, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r12178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14365847314 23219011584 :=
  path (face J) hinv route11r12178 (by decide +kernel)

/-- Row (2,11), `t = 12186 + 19683z`: buyer `14375284498 + 23219011584z`. -/
def route11r12186 : Chain :=
  ⟨⟨14375284498, 23219011584⟩, 17,
    [⟨⟨3365407243, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1121802418, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨5982946228, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r12186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14375284498 23219011584 :=
  path (face J) hinv route11r12186 (by decide +kernel)

/-- Row (2,11), `t = 12250 + 19683z`: buyer `14450781970 + 23219011584z`. -/
def route11r12250 : Chain :=
  ⟨⟨14450781970, 23219011584⟩, 17,
    [⟨⟨6014368027, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r12250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14450781970 23219011584 :=
  path (face J) hinv route11r12250 (by decide +kernel)

/-- Row (2,11), `t = 12269 + 19683z`: buyer `14473195282 + 23219011584z`. -/
def route11r12269 : Chain :=
  ⟨⟨14473195282, 23219011584⟩, 17,
    [⟨⟨12865062475, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨12047392747, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r12269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14473195282 23219011584 :=
  path (face J) hinv route11r12269 (by decide +kernel)

/-- Row (2,11), `t = 12273 + 19683z`: buyer `14477913874 + 23219011584z`. -/
def route11r12273 : Chain :=
  ⟨⟨14477913874, 23219011584⟩, 17,
    [⟨⟨10168301611, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨678652210, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨6025660210, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1694716939, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨11439339355, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r12273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14477913874 23219011584 :=
  path (face J) hinv route11r12273 (by decide +kernel)

/-- Row (2,11), `t = 12280 + 19683z`: buyer `14486171410 + 23219011584z`. -/
def route11r12280 : Chain :=
  ⟨⟨14486171410, 23219011584⟩, 17,
    [⟨⟨9043645492, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3014548498, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r12280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14486171410 23219011584 :=
  path (face J) hinv route11r12280 (by decide +kernel)

/-- Row (2,11), `t = 12295 + 19683z`: buyer `14503866130 + 23219011584z`. -/
def route11r12295 : Chain :=
  ⟨⟨14503866130, 23219011584⟩, 17,
    [⟨⟨12072922930, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨134295058, 214990848⟩, true, 15, 15⟩,
     ⟨⟨3018230740, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r12295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14503866130 23219011584 :=
  path (face J) hinv route11r12295 (by decide +kernel)

/-- Row (2,11), `t = 12354 + 19683z`: buyer `14573465362 + 23219011584z`. -/
def route11r12354 : Chain :=
  ⟨⟨14573465362, 23219011584⟩, 17,
    [⟨⟨7676557867, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1516357108, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨10235410516, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨11514836827, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r12354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14573465362 23219011584 :=
  path (face J) hinv route11r12354 (by decide +kernel)

/-- Row (2,11), `t = 12365 + 19683z`: buyer `14586441490 + 23219011584z`. -/
def route11r12365 : Chain :=
  ⟨⟨14586441490, 23219011584⟩, 17,
    [⟨⟨1215536788, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨6070829131, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨853710292, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨3841696315, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3241431442, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r12365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14586441490 23219011584 :=
  path (face J) hinv route11r12365 (by decide +kernel)

/-- Row (2,11), `t = 12432 + 19683z`: buyer `14665477906 + 23219011584z`. -/
def route11r12432 : Chain :=
  ⟨⟨14665477906, 23219011584⟩, 17,
    [⟨⟨13733378452, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1716672178, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨6103723771, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r12432_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14665477906 23219011584 :=
  path (face J) hinv route11r12432 (by decide +kernel)

/-- Row (2,11), `t = 12608 + 19683z`: buyer `14873095954 + 23219011584z`. -/
def route11r12608 : Chain :=
  ⟨⟨14873095954, 23219011584⟩, 17,
    [⟨⟨1239424660, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨413141554, 644972544⟩, false, 15, 15⟩,
     ⟨⟨6190133716, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6963900436, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3305132434, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r12608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14873095954 23219011584 :=
  path (face J) hinv route11r12608 (by decide +kernel)

/-- Row (2,11), `t = 12689 + 19683z`: buyer `14968647442 + 23219011584z`. -/
def route11r12689 : Chain :=
  ⟨⟨14968647442, 23219011584⟩, 17,
    [⟨⟨1247387284, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨12459803860, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨657059986, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨9344853163, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨3326366098, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r12689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14968647442 23219011584 :=
  path (face J) hinv route11r12689 (by decide +kernel)

/-- Row (2,11), `t = 12724 + 19683z`: buyer `15009935122 + 23219011584z`. -/
def route11r12724 : Chain :=
  ⟨⟨15009935122, 23219011584⟩, 17,
    [⟨⟨10541957140, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12494171467, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r12724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15009935122 23219011584 :=
  path (face J) hinv route11r12724 (by decide +kernel)

/-- Row (2,11), `t = 12753 + 19683z`: buyer `15044144914 + 23219011584z`. -/
def route11r12753 : Chain :=
  ⟨⟨15044144914, 23219011584⟩, 17,
    [⟨⟨4457524402, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨6261323707, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12522647476, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r12753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15044144914 23219011584 :=
  path (face J) hinv route11r12753 (by decide +kernel)

/-- Row (2,11), `t = 12759 + 19683z`: buyer `15051222802 + 23219011584z`. -/
def route11r12759 : Chain :=
  ⟨⟨15051222802, 23219011584⟩, 17,
    [⟨⟨6264269515, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨278726347, 429981696⟩, false, 16, 16⟩,
     ⟨⟨3344716171, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨7047303211, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11892324187, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r12759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15051222802 23219011584 :=
  path (face J) hinv route11r12759 (by decide +kernel)

/-- Row (2,11), `t = 12796 + 19683z`: buyer `15094869778 + 23219011584z`. -/
def route11r12796 : Chain :=
  ⟨⟨15094869778, 23219011584⟩, 17,
    [⟨⟨3533869819, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨4245432139, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨1570608820, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨785304523, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨220866859, 339738624⟩, true, 22, 22⟩,
     ⟨⟨6282435259, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r12796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15094869778 23219011584 :=
  path (face J) hinv route11r12796 (by decide +kernel)

/-- Row (2,11), `t = 12977 + 19683z`: buyer `15308386066 + 23219011584z`. -/
def route11r12977 : Chain :=
  ⟨⟨15308386066, 23219011584⟩, 17,
    [⟨⟨1275698836, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨6371300107, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨199103122, 301989888⟩, false, 25, 25⟩,
     ⟨⟨94496203, 143327232⟩, true, 16, 16⟩,
     ⟨⟨3401863570, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r12977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15308386066 23219011584 :=
  path (face J) hinv route11r12977 (by decide +kernel)

/-- Row (2,11), `t = 12997 + 19683z`: buyer `15331979026 + 23219011584z`. -/
def route11r12997 : Chain :=
  ⟨⟨15331979026, 23219011584⟩, 17,
    [⟨⟨8076104155, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨4312119115, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨10768138939, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2692034731, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨12762238699, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r12997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15331979026 23219011584 :=
  path (face J) hinv route11r12997 (by decide +kernel)

/-- Row (2,11), `t = 13179 + 19683z`: buyer `15546674962 + 23219011584z`. -/
def route11r13179 : Chain :=
  ⟨⟨15546674962, 23219011584⟩, 17,
    [⟨⟨1819821115, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨863704171, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨12283792651, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨9212844466, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨7773337522, 11609505792⟩, true, 16, 16⟩,
     ⟨⟨12940950187, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15546674962 23219011584 :=
  path (face J) hinv route11r13179 (by decide +kernel)

/-- Row (2,11), `t = 13387 + 19683z`: buyer `15792041746 + 23219011584z`. -/
def route11r13387 : Chain :=
  ⟨⟨15792041746, 23219011584⟩, 17,
    [⟨⟨7394170411, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨14788340875, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨616180852, 905969664⟩, true, 25, 25⟩,
     ⟨⟨3286297972, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r13387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15792041746 23219011584 :=
  path (face J) hinv route11r13387 (by decide +kernel)

/-- Row (2,11), `t = 13425 + 19683z`: buyer `15836868370 + 23219011584z`. -/
def route11r13425 : Chain :=
  ⟨⟨15836868370, 23219011584⟩, 17,
    [⟨⟨6591252619, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨73318834, 107495424⟩, false, 14, 14⟩,
     ⟨⟨9886878955, 14495514624⟩, true, 29, 29⟩], 17⟩

theorem row11r13425_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15836868370 23219011584 :=
  path (face J) hinv route11r13425 (by decide +kernel)

/-- Row (2,11), `t = 13445 + 19683z`: buyer `15860461330 + 23219011584z`. -/
def route11r13445 : Chain :=
  ⟨⟨15860461330, 23219011584⟩, 17,
    [⟨⟨1321705108, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨13202144011, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨14098188052, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨4950803890, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3524546962, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r13445_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15860461330 23219011584 :=
  path (face J) hinv route11r13445 (by decide +kernel)

/-- Row (2,11), `t = 13452 + 19683z`: buyer `15868718866 + 23219011584z`. -/
def route11r13452 : Chain :=
  ⟨⟨15868718866, 23219011584⟩, 17,
    [⟨⟨6604508692, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13209017419, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15868718866 23219011584 :=
  path (face J) hinv route11r13452 (by decide +kernel)

/-- Row (2,11), `t = 13543 + 19683z`: buyer `15976066834 + 23219011584z`. -/
def route11r13543 : Chain :=
  ⟨⟨15976066834, 23219011584⟩, 17,
    [⟨⟨5610251179, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨13298373172, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13298373163, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15976066834 23219011584 :=
  path (face J) hinv route11r13543 (by decide +kernel)

/-- Row (2,11), `t = 13609 + 19683z`: buyer `16053923602 + 23219011584z`. -/
def route11r13609 : Chain :=
  ⟨⟨16053923602, 23219011584⟩, 17,
    [⟨⟨6681590290, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨835198795, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2505596338, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨15033578203, 21743271936⟩, true, 28, 28⟩], 17⟩

theorem row11r13609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16053923602 23219011584 :=
  path (face J) hinv route11r13609 (by decide +kernel)

/-- Row (2,11), `t = 13611 + 19683z`: buyer `16056282898 + 23219011584z`. -/
def route11r13611 : Chain :=
  ⟨⟨16056282898, 23219011584⟩, 17,
    [⟨⟨5011929172, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6682572244, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r13611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16056282898 23219011584 :=
  path (face J) hinv route11r13611 (by decide +kernel)

/-- Row (2,11), `t = 13725 + 19683z`: buyer `16190762770 + 23219011584z`. -/
def route11r13725 : Chain :=
  ⟨⟨16190762770, 23219011584⟩, 17,
    [⟨⟨13477084651, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16190762770 23219011584 :=
  path (face J) hinv route11r13725 (by decide +kernel)

/-- Row (2,11), `t = 13728 + 19683z`: buyer `16194301714 + 23219011584z`. -/
def route11r13728 : Chain :=
  ⟨⟨16194301714, 23219011584⟩, 17,
    [⟨⟨5686887826, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3370007611, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r13728_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16194301714 23219011584 :=
  path (face J) hinv route11r13728 (by decide +kernel)

/-- Row (2,11), `t = 13907 + 19683z`: buyer `16405458706 + 23219011584z`. -/
def route11r13907 : Chain :=
  ⟨⟨16405458706, 23219011584⟩, 17,
    [⟨⟨13655796139, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r13907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16405458706 23219011584 :=
  path (face J) hinv route11r13907 (by decide +kernel)

/-- Row (2,11), `t = 13975 + 19683z`: buyer `16485674770 + 23219011584z`. -/
def route11r13975 : Chain :=
  ⟨⟨16485674770, 23219011584⟩, 17,
    [⟨⟨1447302034, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨814107403, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨2572981426, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨3430641970, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6861283732, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r13975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16485674770 23219011584 :=
  path (face J) hinv route11r13975 (by decide +kernel)

/-- Row (2,11), `t = 14057 + 19683z`: buyer `16582405906 + 23219011584z`. -/
def route11r14057 : Chain :=
  ⟨⟨16582405906, 23219011584⟩, 17,
    [⟨⟨1381867156, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨6901542964, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3450770452, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨647019451, 905969664⟩, true, 25, 25⟩,
     ⟨⟨53918299, 75497472⟩, true, 23, 23⟩,
     ⟨⟨3684979090, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r14057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16582405906 23219011584 :=
  path (face J) hinv route11r14057 (by decide +kernel)

/-- Row (2,11), `t = 14092 + 19683z`: buyer `16623693586 + 23219011584z`. -/
def route11r14092 : Chain :=
  ⟨⟨16623693586, 23219011584⟩, 17,
    [⟨⟨3459363346, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6567385204, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨324315307, 452984832⟩, true, 24, 24⟩,
     ⟨⟨3459363355, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r14092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16623693586 23219011584 :=
  path (face J) hinv route11r14092 (by decide +kernel)

/-- Row (2,11), `t = 14138 + 19683z`: buyer `16677957394 + 23219011584z`. -/
def route11r14138 : Chain :=
  ⟨⟨16677957394, 23219011584⟩, 17,
    [⟨⟨1389829780, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨867663892, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨12868795, 17915904⟩, false, 13, 13⟩,
     ⟨⟨2602991764, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨867663883, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨3706212754, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r14138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16677957394 23219011584 :=
  path (face J) hinv route11r14138 (by decide +kernel)

/-- Row (2,11), `t = 14147 + 19683z`: buyer `16688574226 + 23219011584z`. -/
def route11r14147 : Chain :=
  ⟨⟨16688574226, 23219011584⟩, 17,
    [⟨⟨1390714516, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨3472864939, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨14834288404, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1953486379, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨3708572050, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r14147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16688574226 23219011584 :=
  path (face J) hinv route11r14147 (by decide +kernel)

/-- Row (2,11), `t = 14157 + 19683z`: buyer `16700370706 + 23219011584z`. -/
def route11r14157 : Chain :=
  ⟨⟨16700370706, 23219011584⟩, 17,
    [⟨⟨1954867348, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨6950639476, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r14157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16700370706 23219011584 :=
  path (face J) hinv route11r14157 (by decide +kernel)

/-- Row (2,11), `t = 14178 + 19683z`: buyer `16725143314 + 23219011584z`. -/
def route11r14178 : Chain :=
  ⟨⟨16725143314, 23219011584⟩, 17,
    [⟨⟨15662136907, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨13921899508, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r14178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16725143314 23219011584 :=
  path (face J) hinv route11r14178 (by decide +kernel)

/-- Row (2,11), `t = 14182 + 19683z`: buyer `16729861906 + 23219011584z`. -/
def route11r14182 : Chain :=
  ⟨⟨16729861906, 23219011584⟩, 17,
    [⟨⟨6962913595, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2611092628, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨15299371, 21233664⟩, true, 18, 18⟩,
     ⟨⟨1740728404, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r14182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16729861906 23219011584 :=
  path (face J) hinv route11r14182 (by decide +kernel)

/-- Row (2,11), `t = 14269 + 19683z`: buyer `16832491282 + 23219011584z`. -/
def route11r14269 : Chain :=
  ⟨⟨16832491282, 23219011584⟩, 17,
    [⟨⟨4987404811, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨10508441419, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨14011255252, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r14269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16832491282 23219011584 :=
  path (face J) hinv route11r14269 (by decide +kernel)

/-- Row (2,11), `t = 14299 + 19683z`: buyer `16867880722 + 23219011584z`. -/
def route11r14299 : Chain :=
  ⟨⟨16867880722, 23219011584⟩, 17,
    [⟨⟨14232274354, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨14040713179, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2632633723, 3623878656⟩, false, 27, 27⟩], 17⟩

theorem row11r14299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16867880722 23219011584 :=
  path (face J) hinv route11r14299 (by decide +kernel)

/-- Row (2,11), `t = 14339 + 19683z`: buyer `16915066642 + 23219011584z`. -/
def route11r14339 : Chain :=
  ⟨⟨16915066642, 23219011584⟩, 17,
    [⟨⟨7517807380, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨494999668, 679477248⟩, true, 23, 23⟩,
     ⟨⟨7039995220, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r14339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16915066642 23219011584 :=
  path (face J) hinv route11r14339 (by decide +kernel)

/-- Row (2,11), `t = 14521 + 19683z`: buyer `17129762578 + 23219011584z`. -/
def route11r14521 : Chain :=
  ⟨⟨17129762578, 23219011584⟩, 17,
    [⟨⟨3383656795, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4511542420, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨7129352242, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7129350964, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r14521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17129762578 23219011584 :=
  path (face J) hinv route11r14521 (by decide +kernel)

/-- Row (2,11), `t = 14650 + 19683z`: buyer `17281937170 + 23219011584z`. -/
def route11r14650 : Chain :=
  ⟨⟨17281937170, 23219011584⟩, 17,
    [⟨⟨13654863892, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨4045885588, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨810090802, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨12137656852, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨899085691, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r14650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17281937170 23219011584 :=
  path (face J) hinv route11r14650 (by decide +kernel)

/-- Row (2,11), `t = 14724 + 19683z`: buyer `17369231122 + 23219011584z`. -/
def route11r14724 : Chain :=
  ⟨⟨17369231122, 23219011584⟩, 17,
    [⟨⟨5146438834, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨814182706, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨7229016946, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1355440699, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨14458033972, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r14724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17369231122 23219011584 :=
  path (face J) hinv route11r14724 (by decide +kernel)

/-- Row (2,11), `t = 14738 + 19683z`: buyer `17385746194 + 23219011584z`. -/
def route11r14738 : Chain :=
  ⟨⟨17385746194, 23219011584⟩, 17,
    [⟨⟨1448812180, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨7235890507, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨8140376818, 10871635968⟩, false, 27, 27⟩], 17⟩

theorem row11r14738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17385746194 23219011584 :=
  path (face J) hinv route11r14738 (by decide +kernel)

/-- Row (2,11), `t = 14756 + 19683z`: buyer `17406979858 + 23219011584z`. -/
def route11r14756 : Chain :=
  ⟨⟨17406979858, 23219011584⟩, 17,
    [⟨⟨1450581652, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨382046194, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1289405899, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨14489455771, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r14756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17406979858 23219011584 :=
  path (face J) hinv route11r14756 (by decide +kernel)

/-- Row (2,11), `t = 14758 + 19683z`: buyer `17409339154 + 23219011584z`. -/
def route11r14758 : Chain :=
  ⟨⟨17409339154, 23219011584⟩, 17,
    [⟨⟨13755527227, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨3622854907, 4831838208⟩, true, 29, 29⟩], 17⟩

theorem row11r14758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17409339154 23219011584 :=
  path (face J) hinv route11r14758 (by decide +kernel)

/-- Row (2,11), `t = 14795 + 19683z`: buyer `17452986130 + 23219011584z`. -/
def route11r14795 : Chain :=
  ⟨⟨17452986130, 23219011584⟩, 17,
    [⟨⟨1454415508, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨7263875602, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨15513765652, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨95763979, 127401984⟩, false, 19, 19⟩,
     ⟨⟨3878441362, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r14795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17452986130 23219011584 :=
  path (face J) hinv route11r14795 (by decide +kernel)

/-- Row (2,11), `t = 14893 + 19683z`: buyer `17568591634 + 23219011584z`. -/
def route11r14893 : Chain :=
  ⟨⟨17568591634, 23219011584⟩, 17,
    [⟨⟨13881356308, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨514124308, 679477248⟩, true, 23, 23⟩,
     ⟨⟨913998772, 1207959552⟩, false, 27, 27⟩], 17⟩

theorem row11r14893_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17568591634 23219011584 :=
  path (face J) hinv route11r14893 (by decide +kernel)

/-- Row (2,11), `t = 14910 + 19683z`: buyer `17588645650 + 23219011584z`. -/
def route11r14910 : Chain :=
  ⟨⟨17588645650, 23219011584⟩, 17,
    [⟨⟨8235378667, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨81428914, 107495424⟩, true, 14, 14⟩,
     ⟨⟨2680786, 3538944⟩, true, 17, 17⟩,
     ⟨⟨1830084148, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r14910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17588645650 23219011584 :=
  path (face J) hinv route11r14910 (by decide +kernel)

/-- Row (2,11), `t = 15040 + 19683z`: buyer `17741999890 + 23219011584z`. -/
def route11r15040 : Chain :=
  ⟨⟨17741999890, 23219011584⟩, 17,
    [⟨⟨12460773547, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1557596692, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨7384162123, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r15040_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17741999890 23219011584 :=
  path (face J) hinv route11r15040 (by decide +kernel)

/-- Row (2,11), `t = 15135 + 19683z`: buyer `17854066450 + 23219011584z`. -/
def route11r15135 : Chain :=
  ⟨⟨17854066450, 23219011584⟩, 17,
    [⟨⟨8473707316, 11019960576⟩, false, 8, 8⟩,
     ⟨⟨7053458347, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2786551444, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨7430803858, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r15135_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17854066450 23219011584 :=
  path (face J) hinv route11r15135 (by decide +kernel)

/-- Row (2,11), `t = 15304 + 19683z`: buyer `18053426962 + 23219011584z`. -/
def route11r15304 : Chain :=
  ⟨⟨18053426962, 23219011584⟩, 17,
    [⟨⟨3169874683, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨846254386, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨792468667, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨1056624859, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨15027554098, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r15304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18053426962 23219011584 :=
  path (face J) hinv route11r15304 (by decide +kernel)

/-- Row (2,11), `t = 15361 + 19683z`: buyer `18120666898 + 23219011584z`. -/
def route11r15361 : Chain :=
  ⟨⟨18120666898, 23219011584⟩, 17,
    [⟨⟨7158781963, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨7541762068, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1885439188, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨11047483, 14155776⟩, true, 19, 19⟩,
     ⟨⟨15083524180, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r15361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18120666898 23219011584 :=
  path (face J) hinv route11r15361 (by decide +kernel)

/-- Row (2,11), `t = 15404 + 19683z`: buyer `18171391762 + 23219011584z`. -/
def route11r15404 : Chain :=
  ⟨⟨18171391762, 23219011584⟩, 17,
    [⟨⟨5672155195, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1418038795, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨265882258, 339738624⟩, true, 22, 22⟩,
     ⟨⟨7562873611, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6381174610, 8153726976⟩, false, 25, 25⟩], 17⟩

theorem row11r15404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18171391762 23219011584 :=
  path (face J) hinv route11r15404 (by decide +kernel)

/-- Row (2,11), `t = 15484 + 19683z`: buyer `18265763602 + 23219011584z`. -/
def route11r15484 : Chain :=
  ⟨⟨18265763602, 23219011584⟩, 17,
    [⟨⟨6414314770, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨451006507, 573308928⟩, true, 18, 18⟩,
     ⟨⟨15204301723, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r15484_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18265763602 23219011584 :=
  path (face J) hinv route11r15484 (by decide +kernel)

/-- Row (2,11), `t = 15556 + 19683z`: buyer `18350698258 + 23219011584z`. -/
def route11r15556 : Chain :=
  ⟨⟨18350698258, 23219011584⟩, 17,
    [⟨⟨15483401650, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨11456250571, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1208276434, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨238671883, 301989888⟩, true, 25, 25⟩,
     ⟨⟨11456250580, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r15556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18350698258 23219011584 :=
  path (face J) hinv route11r15556 (by decide +kernel)

/-- Row (2,11), `t = 15586 + 19683z`: buyer `18386087698 + 23219011584z`. -/
def route11r15586 : Chain :=
  ⟨⟨18386087698, 23219011584⟩, 17,
    [⟨⟨17217516052, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨2152189396, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨17955163, 22674816⟩, true, 7, 7⟩,
     ⟨⟨7652229355, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r15586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18386087698 23219011584 :=
  path (face J) hinv route11r15586 (by decide +kernel)

/-- Row (2,11), `t = 15613 + 19683z`: buyer `18417938194 + 23219011584z`. -/
def route11r15613 : Chain :=
  ⟨⟨18417938194, 23219011584⟩, 17,
    [⟨⟨7665485428, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2874557035, 3623878656⟩, false, 27, 27⟩], 17⟩

theorem row11r15613_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18417938194 23219011584 :=
  path (face J) hinv route11r15613 (by decide +kernel)

/-- Row (2,11), `t = 15666 + 19683z`: buyer `18480459538 + 23219011584z`. -/
def route11r15666 : Chain :=
  ⟨⟨18480459538, 23219011584⟩, 17,
    [⟨⟨15383013211, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r15666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18480459538 23219011584 :=
  path (face J) hinv route11r15666 (by decide +kernel)

/-- Row (2,11), `t = 15848 + 19683z`: buyer `18695155474 + 23219011584z`. -/
def route11r15848 : Chain :=
  ⟨⟨18695155474, 23219011584⟩, 17,
    [⟨⟨1557929620, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1945215604, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨547091956, 679477248⟩, false, 23, 23⟩,
     ⟨⟨2188367380, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4154478994, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r15848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18695155474 23219011584 :=
  path (face J) hinv route11r15848 (by decide +kernel)

/-- Row (2,11), `t = 15850 + 19683z`: buyer `18697514770 + 23219011584z`. -/
def route11r15850 : Chain :=
  ⟨⟨18697514770, 23219011584⟩, 17,
    [⟨⟨486365266, 603979776⟩, true, 26, 26⟩,
     ⟨⟨5836382731, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨5836382740, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨3890922139, 4831838208⟩, true, 29, 29⟩], 17⟩

theorem row11r15850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18697514770 23219011584 :=
  path (face J) hinv route11r15850 (by decide +kernel)

/-- Row (2,11), `t = 15859 + 19683z`: buyer `18708131602 + 23219011584z`. -/
def route11r15859 : Chain :=
  ⟨⟨18708131602, 23219011584⟩, 17,
    [⟨⟨15784986034, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨6569659378, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨7786262971, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r15859_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18708131602 23219011584 :=
  path (face J) hinv route11r15859 (by decide +kernel)

/-- Row (2,11), `t = 16041 + 19683z`: buyer `18922827538 + 23219011584z`. -/
def route11r16041 : Chain :=
  ⟨⟨18922827538, 23219011584⟩, 17,
    [⟨⟨2953357012, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨5606763796, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨7875618715, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r16041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18922827538 23219011584 :=
  path (face J) hinv route11r16041 (by decide +kernel)

/-- Row (2,11), `t = 16045 + 19683z`: buyer `18927546130 + 23219011584z`. -/
def route11r16045 : Chain :=
  ⟨⟨18927546130, 23219011584⟩, 17,
    [⟨⟨9970065451, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨18483931, 22674816⟩, false, 7, 7⟩,
     ⟨⟨7877582299, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1969395643, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨7877582578, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r16045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18927546130 23219011584 :=
  path (face J) hinv route11r16045 (by decide +kernel)

/-- Row (2,11), `t = 16055 + 19683z`: buyer `18939342610 + 23219011584z`. -/
def route11r16055 : Chain :=
  ⟨⟨18939342610, 23219011584⟩, 17,
    [⟨⟨1578278548, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨15764984587, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨16834971412, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨116909515, 143327232⟩, true, 16, 16⟩,
     ⟨⟨4208742802, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r16055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18939342610 23219011584 :=
  path (face J) hinv route11r16055 (by decide +kernel)

/-- Row (2,11), `t = 16133 + 19683z`: buyer `19031355154 + 23219011584z`. -/
def route11r16133 : Chain :=
  ⟨⟨19031355154, 23219011584⟩, 17,
    [⟨⟨1585946260, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨1879640011, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨1879640020, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨3960393787, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3960393778, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6683164498, 8153726976⟩, false, 25, 25⟩], 17⟩

theorem row11r16133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19031355154 23219011584 :=
  path (face J) hinv route11r16133 (by decide +kernel)

/-- Row (2,11), `t = 16244 + 19683z`: buyer `19162296082 + 23219011584z`. -/
def route11r16244 : Chain :=
  ⟨⟨19162296082, 23219011584⟩, 17,
    [⟨⟨1596858004, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨3193716043, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨1993821202, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6729146587, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨4258288018, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r16244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19162296082 23219011584 :=
  path (face J) hinv route11r16244 (by decide +kernel)

/-- Row (2,11), `t = 16314 + 19683z`: buyer `19244871442 + 23219011584z`. -/
def route11r16314 : Chain :=
  ⟨⟨19244871442, 23219011584⟩, 17,
    [⟨⟨6758144155, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8009652331, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r16314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19244871442 23219011584 :=
  path (face J) hinv route11r16314 (by decide +kernel)

/-- Row (2,11), `t = 16405 + 19683z`: buyer `19352219410 + 23219011584z`. -/
def route11r16405 : Chain :=
  ⟨⟨19352219410, 23219011584⟩, 17,
    [⟨⟨2265280363, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨849480139, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨424740043, 509607936⟩, true, 21, 21⟩,
     ⟨⟨8054330203, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r16405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19352219410 23219011584 :=
  path (face J) hinv route11r16405 (by decide +kernel)

/-- Row (2,11), `t = 16422 + 19683z`: buyer `19372273426 + 23219011584z`. -/
def route11r16422 : Chain :=
  ⟨⟨19372273426, 23219011584⟩, 17,
    [⟨⟨8062676596, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1913310955, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨4031338132, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3023503732, 3623878656⟩, false, 27, 27⟩], 17⟩

theorem row11r16422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19372273426 23219011584 :=
  path (face J) hinv route11r16422 (by decide +kernel)

/-- Row (2,11), `t = 16519 + 19683z`: buyer `19486699282 + 23219011584z`. -/
def route11r16519 : Chain :=
  ⟨⟨19486699282, 23219011584⟩, 17,
    [⟨⟨16441902514, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨12165450418, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨8110300276, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨285127723, 339738624⟩, true, 22, 22⟩,
     ⟨⟨12165450427, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r16519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19486699282 23219011584 :=
  path (face J) hinv route11r16519 (by decide +kernel)

/-- Row (2,11), `t = 16577 + 19683z`: buyer `19555118866 + 23219011584z`. -/
def route11r16577 : Chain :=
  ⟨⟨19555118866, 23219011584⟩, 17,
    [⟨⟨8138776267, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1144515412, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨127168372, 150994944⟩, false, 24, 24⟩,
     ⟨⟨2289030706, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨19096795, 22674816⟩, true, 7, 7⟩,
     ⟨⟨4345581970, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r16577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19555118866 23219011584 :=
  path (face J) hinv route11r16577 (by decide +kernel)

/-- Row (2,11), `t = 16591 + 19683z`: buyer `19571633938 + 23219011584z`. -/
def route11r16591 : Chain :=
  ⟨⟨19571633938, 23219011584⟩, 17,
    [⟨⟨16513566130, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨5799002644, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8145649810, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4581928018, 5435817984⟩, false, 26, 26⟩], 17⟩

theorem row11r16591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19571633938 23219011584 :=
  path (face J) hinv route11r16591 (by decide +kernel)

/-- Row (2,11), `t = 16784 + 19683z`: buyer `19799306002 + 23219011584z`. -/
def route11r16784 : Chain :=
  ⟨⟨19799306002, 23219011584⟩, 17,
    [⟨⟨1649942164, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨4120203115, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17599383316, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨122217931, 143327232⟩, true, 16, 16⟩,
     ⟨⟨4399845778, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r16784_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19799306002 23219011584 :=
  path (face J) hinv route11r16784 (by decide +kernel)

/-- Row (2,11), `t = 16827 + 19683z`: buyer `19850030866 + 23219011584z`. -/
def route11r16827 : Chain :=
  ⟨⟨19850030866, 23219011584⟩, 17,
    [⟨⟨2065379419, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨5227991668, 6115295232⟩, false, 23, 23⟩], 17⟩

theorem row11r16827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19850030866 23219011584 :=
  path (face J) hinv route11r16827 (by decide +kernel)

/-- Row (2,11), `t = 16951 + 19683z`: buyer `19996307218 + 23219011584z`. -/
def route11r16951 : Chain :=
  ⟨⟨19996307218, 23219011584⟩, 17,
    [⟨⟨3949887835, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨18725394187, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨6241798036, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8322397435, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r16951_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19996307218 23219011584 :=
  path (face J) hinv route11r16951 (by decide +kernel)

/-- Row (2,11), `t = 16973 + 19683z`: buyer `20022259474 + 23219011584z`. -/
def route11r16973 : Chain :=
  ⟨⟨20022259474, 23219011584⟩, 17,
    [⟨⟨1668521620, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨4166599339, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4449390994, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r16973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20022259474 23219011584 :=
  path (face J) hinv route11r16973 (by decide +kernel)

/-- Row (2,11), `t = 17092 + 19683z`: buyer `20162637586 + 23219011584z`. -/
def route11r17092 : Chain :=
  ⟨⟨20162637586, 23219011584⟩, 17,
    [⟨⟨8391623572, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7965486667, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨524476459, 603979776⟩, false, 26, 26⟩,
     ⟨⟨18881153074, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r17092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20162637586 23219011584 :=
  path (face J) hinv route11r17092 (by decide +kernel)

/-- Row (2,11), `t = 17178 + 19683z`: buyer `20264087314 + 23219011584z`. -/
def route11r17178 : Chain :=
  ⟨⟨20264087314, 23219011584⟩, 17,
    [⟨⟨4216923307, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨527115403, 603979776⟩, false, 26, 26⟩,
     ⟨⟨4216923316, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r17178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20264087314 23219011584 :=
  path (face J) hinv route11r17178 (by decide +kernel)

/-- Row (2,11), `t = 17206 + 19683z`: buyer `20297117458 + 23219011584z`. -/
def route11r17206 : Chain :=
  ⟨⟨20297117458, 23219011584⟩, 17,
    [⟨⟨16895187307, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14255314363, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1055949211, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨19007085844, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6335695252, 7247757312⟩, false, 28, 28⟩], 17⟩

theorem row11r17206_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20297117458 23219011584 :=
  path (face J) hinv route11r17206 (by decide +kernel)

/-- Row (2,11), `t = 17215 + 19683z`: buyer `20307734290 + 23219011584z`. -/
def route11r17215 : Chain :=
  ⟨⟨20307734290, 23219011584⟩, 17,
    [⟨⟨9508513906, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨12678018580, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2113003090, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r17215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20307734290 23219011584 :=
  path (face J) hinv route11r17215 (by decide +kernel)

/-- Row (2,11), `t = 17362 + 19683z`: buyer `20481142546 + 23219011584z`. -/
def route11r17362 : Chain :=
  ⟨⟨20481142546, 23219011584⟩, 17,
    [⟨⟨17280964018, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨17048368603, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1348552594, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨6068486674, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨10788420763, 12230590464⟩, true, 24, 24⟩], 17⟩

theorem row11r17362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20481142546 23219011584 :=
  path (face J) hinv route11r17362 (by decide +kernel)

/-- Row (2,11), `t = 17485 + 19683z`: buyer `20626239250 + 23219011584z`. -/
def route11r17485 : Chain :=
  ⟨⟨20626239250, 23219011584⟩, 17,
    [⟨⟨17403389362, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨4828822354, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨17169146155, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r17485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20626239250 23219011584 :=
  path (face J) hinv route11r17485 (by decide +kernel)

/-- Row (2,11), `t = 17698 + 19683z`: buyer `20877504274 + 23219011584z`. -/
def route11r17698 : Chain :=
  ⟨⟨20877504274, 23219011584⟩, 17,
    [⟨⟨8247902923, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨17378297515, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r17698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20877504274 23219011584 :=
  path (face J) hinv route11r17698 (by decide +kernel)

/-- Row (2,11), `t = 17792 + 19683z`: buyer `20988391186 + 23219011584z`. -/
def route11r17792 : Chain :=
  ⟨⟨20988391186, 23219011584⟩, 17,
    [⟨⟨1749032596, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨545956219, 603979776⟩, false, 26, 26⟩,
     ⟨⟨3685204468, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨4664086930, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r17792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20988391186 23219011584 :=
  path (face J) hinv route11r17792 (by decide +kernel)

/-- Row (2,11), `t = 17819 + 19683z`: buyer `21020241682 + 23219011584z`. -/
def route11r17819 : Chain :=
  ⟨⟨21020241682, 23219011584⟩, 17,
    [⟨⟨1751686804, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨17497111348, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨922699252, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨13122832690, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4671164818, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r17819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21020241682 23219011584 :=
  path (face J) hinv route11r17819 (by decide +kernel)

/-- Row (2,11), `t = 17943 + 19683z`: buyer `21166518034 + 23219011584z`. -/
def route11r17943 : Chain :=
  ⟨⟨21166518034, 23219011584⟩, 17,
    [⟨⟨17859249586, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨3716480530, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨2202358834, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨6607076500, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨16724162395, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r17943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21166518034 23219011584 :=
  path (face J) hinv route11r17943 (by decide +kernel)

/-- Row (2,11), `t = 18001 + 19683z`: buyer `21234937618 + 23219011584z`. -/
def route11r18001 : Chain :=
  ⟨⟨21234937618, 23219011584⟩, 17,
    [⟨⟨12583666738, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨17675822683, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r18001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21234937618 23219011584 :=
  path (face J) hinv route11r18001 (by decide +kernel)

/-- Row (2,11), `t = 18016 + 19683z`: buyer `21252632338 + 23219011584z`. -/
def route11r18016 : Chain :=
  ⟨⟨21252632338, 23219011584⟩, 17,
    [⟨⟨13267913707, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨5977302859, 6530347008⟩, false, 12, 12⟩,
     ⟨⟨8396101684, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨8845275826, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r18016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21252632338 23219011584 :=
  path (face J) hinv route11r18016 (by decide +kernel)

/-- Row (2,11), `t = 18035 + 19683z`: buyer `21275045650 + 23219011584z`. -/
def route11r18035 : Chain :=
  ⟨⟨21275045650, 23219011584⟩, 17,
    [⟨⟨1772920468, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨4427302123, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨18911151892, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨2490357268, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨4727787922, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r18035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21275045650 23219011584 :=
  path (face J) hinv route11r18035 (by decide +kernel)

/-- Row (2,11), `t = 18105 + 19683z`: buyer `21357621010 + 23219011584z`. -/
def route11r18105 : Chain :=
  ⟨⟨21357621010, 23219011584⟩, 17,
    [⟨⟨20000186443, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨15000139540, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨8888971762, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨16875157339, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r18105_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21357621010 23219011584 :=
  path (face J) hinv route11r18105 (by decide +kernel)

/-- Row (2,11), `t = 18130 + 19683z`: buyer `21387112210 + 23219011584z`. -/
def route11r18130 : Chain :=
  ⟨⟨21387112210, 23219011584⟩, 17,
    [⟨⟨18045375922, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨6336922132, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨8901245908, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r18130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21387112210 23219011584 :=
  path (face J) hinv route11r18130 (by decide +kernel)

/-- Row (2,11), `t = 18242 + 19683z`: buyer `21519232786 + 23219011584z`. -/
def route11r18242 : Chain :=
  ⟨⟨21519232786, 23219011584⟩, 17,
    [⟨⟨1793269396, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨17912468116, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4782051730, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r18242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21519232786 23219011584 :=
  path (face J) hinv route11r18242 (by decide +kernel)

/-- Row (2,11), `t = 18440 + 19683z`: buyer `21752803090 + 23219011584z`. -/
def route11r18440 : Chain :=
  ⟨⟨21752803090, 23219011584⟩, 17,
    [⟨⟨1812733588, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨9053445259, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨13580168203, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨119356939, 127401984⟩, false, 19, 19⟩,
     ⟨⟨4833956242, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r18440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21752803090 23219011584 :=
  path (face J) hinv route11r18440 (by decide +kernel)

/-- Row (2,11), `t = 18490 + 19683z`: buyer `21811785490 + 23219011584z`. -/
def route11r18490 : Chain :=
  ⟨⟨21811785490, 23219011584⟩, 17,
    [⟨⟨4308500827, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨9077993515, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9077993524, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9077993650, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨13616990299, 14495514624⟩, true, 29, 29⟩], 17⟩

theorem row11r18490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21811785490 23219011584 :=
  path (face J) hinv route11r18490 (by decide +kernel)

/-- Row (2,11), `t = 18492 + 19683z`: buyer `21814144786 + 23219011584z`. -/
def route11r18492 : Chain :=
  ⟨⟨21814144786, 23219011584⟩, 17,
    [⟨⟨9078975442, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10213847371, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨538620859, 573308928⟩, false, 18, 18⟩,
     ⟨⟨20427694795, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r18492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21814144786 23219011584 :=
  path (face J) hinv route11r18492 (by decide +kernel)

/-- Row (2,11), `t = 18510 + 19683z`: buyer `21835378450 + 23219011584z`. -/
def route11r18510 : Chain :=
  ⟨⟨21835378450, 23219011584⟩, 17,
    [⟨⟨18423600562, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨4543906420, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3833921044, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨1703964907, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨17252644699, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r18510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21835378450 23219011584 :=
  path (face J) hinv route11r18510 (by decide +kernel)

/-- Row (2,11), `t = 18512 + 19683z`: buyer `21837737746 + 23219011584z`. -/
def route11r18512 : Chain :=
  ⟨⟨21837737746, 23219011584⟩, 17,
    [⟨⟨1819811476, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨2272198708, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨20449792180, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6816596212, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨4852830610, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r18512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21837737746 23219011584 :=
  path (face J) hinv route11r18512 (by decide +kernel)

/-- Row (2,11), `t = 18672 + 19683z`: buyer `22026481426 + 23219011584z`. -/
def route11r18672 : Chain :=
  ⟨⟨22026481426, 23219011584⟩, 17,
    [⟨⟨11602426411, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1631591218, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨18334698571, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9167349268, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17403639643, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r18672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22026481426 23219011584 :=
  path (face J) hinv route11r18672 (by decide +kernel)

/-- Row (2,11), `t = 18676 + 19683z`: buyer `22031200018 + 23219011584z`. -/
def route11r18676 : Chain :=
  ⟨⟨22031200018, 23219011584⟩, 17,
    [⟨⟨2901227986, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨3263881492, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨9169313140, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r18676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22031200018 23219011584 :=
  path (face J) hinv route11r18676 (by decide +kernel)

/-- Row (2,11), `t = 18788 + 19683z`: buyer `22163320594 + 23219011584z`. -/
def route11r18788 : Chain :=
  ⟨⟨22163320594, 23219011584⟩, 17,
    [⟨⟨9224301268, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨18448602580, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r18788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22163320594 23219011584 :=
  path (face J) hinv route11r18788 (by decide +kernel)

/-- Row (2,11), `t = 18852 + 19683z`: buyer `22238818066 + 23219011584z`. -/
def route11r18852 : Chain :=
  ⟨⟨22238818066, 23219011584⟩, 17,
    [⟨⟨9255723067, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8785705906, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨10412688475, 10871635968⟩, true, 27, 27⟩], 17⟩

theorem row11r18852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22238818066 23219011584 :=
  path (face J) hinv route11r18852 (by decide +kernel)

/-- Row (2,11), `t = 18879 + 19683z`: buyer `22270668562 + 23219011584z`. -/
def route11r18879 : Chain :=
  ⟨⟨22270668562, 23219011584⟩, 17,
    [⟨⟨10569868084, 11019960576⟩, false, 8, 8⟩,
     ⟨⟨5865525874, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨3475867186, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨18537958324, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r18879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22270668562 23219011584 :=
  path (face J) hinv route11r18879 (by decide +kernel)

/-- Row (2,11), `t = 18911 + 19683z`: buyer `22308417298 + 23219011584z`. -/
def route11r18911 : Chain :=
  ⟨⟨22308417298, 23219011584⟩, 17,
    [⟨⟨19829704267, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨18569380123, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r18911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22308417298 23219011584 :=
  path (face J) hinv route11r18911 (by decide +kernel)

/-- Row (2,11), `t = 18913 + 19683z`: buyer `22310776594 + 23219011584z`. -/
def route11r18913 : Chain :=
  ⟨⟨22310776594, 23219011584⟩, 17,
    [⟨⟨18824717746, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨6610600468, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨18571343986, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r18913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22310776594 23219011584 :=
  path (face J) hinv route11r18913 (by decide +kernel)

/-- Row (2,11), `t = 19108 + 19683z`: buyer `22540807954 + 23219011584z`. -/
def route11r19108 : Chain :=
  ⟨⟨22540807954, 23219011584⟩, 17,
    [⟨⟨13357515826, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨659630386, 679477248⟩, true, 23, 23⟩,
     ⟨⟨3339378964, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨9381410290, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r19108_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22540807954 23219011584 :=
  path (face J) hinv route11r19108 (by decide +kernel)

/-- Row (2,11), `t = 19152 + 19683z`: buyer `22592712466 + 23219011584z`. -/
def route11r19152 : Chain :=
  ⟨⟨22592712466, 23219011584⟩, 17,
    [⟨⟨6694137010, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨9403012756, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1175376754, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨661149460, 679477248⟩, true, 23, 23⟩,
     ⟨⟨18806025556, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r19152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22592712466 23219011584 :=
  path (face J) hinv route11r19152 (by decide +kernel)

/-- Row (2,11), `t = 19243 + 19683z`: buyer `22700060434 + 23219011584z`. -/
def route11r19243 : Chain :=
  ⟨⟨22700060434, 23219011584⟩, 17,
    [⟨⟨13451887666, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨2361922507, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨18895381300, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r19243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22700060434 23219011584 :=
  path (face J) hinv route11r19243 (by decide +kernel)

/-- Row (2,11), `t = 19250 + 19683z`: buyer `22708317970 + 23219011584z`. -/
def route11r19250 : Chain :=
  ⟨⟨22708317970, 23219011584⟩, 17,
    [⟨⟨1892359828, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨9451127476, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨590695435, 603979776⟩, false, 26, 26⟩,
     ⟨⟨22176091, 22674816⟩, true, 7, 7⟩,
     ⟨⟨5046292882, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r19250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22708317970 23219011584 :=
  path (face J) hinv route11r19250 (by decide +kernel)

/-- Row (2,11), `t = 19275 + 19683z`: buyer `22737809170 + 23219011584z`. -/
def route11r19275 : Chain :=
  ⟨⟨22737809170, 23219011584⟩, 17,
    [⟨⟨7097551147, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨7097551156, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨9463401586, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2365850395, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨18926803099, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r19275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22737809170 23219011584 :=
  path (face J) hinv route11r19275 (by decide +kernel)

/-- Row (2,11), `t = 19429 + 19683z`: buyer `22919474962 + 23219011584z`. -/
def route11r19429 : Chain :=
  ⟨⟨22919474962, 23219011584⟩, 17,
    [⟨⟨6036404914, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2012134987, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨2384752564, 2415919104⟩, false, 28, 28⟩], 17⟩

theorem row11r19429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22919474962 23219011584 :=
  path (face J) hinv route11r19429 (by decide +kernel)

/-- Row (2,11), `t = 19468 + 19683z`: buyer `22965481234 + 23219011584z`. -/
def route11r19468 : Chain :=
  ⟨⟨22965481234, 23219011584⟩, 17,
    [⟨⟨9558157915, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r19468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22965481234 23219011584 :=
  path (face J) hinv route11r19468 (by decide +kernel)

/-- Row (2,11), `t = 19538 + 19683z`: buyer `23048056594 + 23219011584z`. -/
def route11r19538 : Chain :=
  ⟨⟨23048056594, 23219011584⟩, 17,
    [⟨⟨1920671380, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨19185051124, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20487161620, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨142271947, 143327232⟩, true, 16, 16⟩,
     ⟨⟨5121790354, 5159780352⟩, false, 18, 18⟩], 17⟩

theorem row11r19538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23048056594 23219011584 :=
  path (face J) hinv route11r19538 (by decide +kernel)

/-- Row (2,11), `t = 19644 + 19683z`: buyer `23173099282 + 23219011584z`. -/
def route11r19644 : Chain :=
  ⟨⟨23173099282, 23219011584⟩, 17,
    [⟨⟨19552302514, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨9644567860, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨16275208276, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨18309609307, 18345885696⟩, true, 23, 23⟩], 17⟩

theorem row11r19644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23173099282 23219011584 :=
  path (face J) hinv route11r19644 (by decide +kernel)

/-- Row (2,11), `t = 19654 + 19683z`: buyer `23184895762 + 23219011584z`. -/
def route11r19654 : Chain :=
  ⟨⟨23184895762, 23219011584⟩, 17,
    [⟨⟨9159464971, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1086791986, 1088391168⟩, false, 11, 11⟩,
     ⟨⟨4579732468, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨1356957739, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1526577499, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨9649477522, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r19654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23184895762 23219011584 :=
  path (face J) hinv route11r19654 (by decide +kernel)

/-- Row (2,11), `t = 19672 + 19683z`: buyer `23206129426 + 23219011584z`. -/
def route11r19672 : Chain :=
  ⟨⟨23206129426, 23219011584⟩, 17,
    [⟨⟨6111902386, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨63665650, 63700992⟩, true, 18, 18⟩,
     ⟨⟨4829157451, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r19672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23206129426 23219011584 :=
  path (face J) hinv route11r19672 (by decide +kernel)

/-- Row (2,12), `t = 46 + 19683z`: buyer `109211410 + 46438023168z`. -/
def route12r46 : Chain :=
  ⟨⟨109211410, 46438023168⟩, 18,
    [⟨⟨90906859, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r46_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109211410 46438023168 :=
  path (face J) hinv route12r46 (by decide +kernel)

/-- Row (2,12), `t = 80 + 19683z`: buyer `189427474 + 46438023168z`. -/
def route12r80 : Chain :=
  ⟨⟨189427474, 46438023168⟩, 18,
    [⟨⟨37417771, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨33260203, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨8879419, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨126285067, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨78839092, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r80_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189427474 46438023168 :=
  path (face J) hinv route12r80 (by decide +kernel)

/-- Row (2,12), `t = 94 + 19683z`: buyer `222457618 + 46438023168z`. -/
def route12r94 : Chain :=
  ⟨⟨222457618, 46438023168⟩, 18,
    [⟨⟨58589659, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨23146516, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨46293067, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨52079698, 10871635968⟩, false, 27, 27⟩], 18⟩

theorem row12r94_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 222457618 46438023168 :=
  path (face J) hinv route12r94 (by decide +kernel)

/-- Row (2,12), `t = 262 + 19683z`: buyer `618819346 + 46438023168z`. -/
def route12r262 : Chain :=
  ⟨⟨618819346, 46438023168⟩, 18,
    [⟨⟨257550571, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨244471924, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨257550580, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 618819346 46438023168 :=
  path (face J) hinv route12r262 (by decide +kernel)

/-- Row (2,12), `t = 276 + 19683z`: buyer `651849490 + 46438023168z`. -/
def route12r276 : Chain :=
  ⟨⟨651849490, 46438023168⟩, 18,
    [⟨⟨18106930, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨271297684, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1005940, 71663616⟩, false, 15, 15⟩,
     ⟨⟨4239019, 301989888⟩, false, 25, 25⟩,
     ⟨⟨144855442, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 651849490 46438023168 :=
  path (face J) hinv route12r276 (by decide +kernel)

/-- Row (2,12), `t = 409 + 19683z`: buyer `965635858 + 46438023168z`. -/
def route12r409 : Chain :=
  ⟨⟨965635858, 46438023168⟩, 18,
    [⟨⟨508647691, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1324603, 63700992⟩, true, 18, 18⟩,
     ⟨⟨803788948, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 965635858 46438023168 :=
  path (face J) hinv route12r409 (by decide +kernel)

/-- Row (2,12), `t = 444 + 19683z`: buyer `1048211218 + 46438023168z`. -/
def route12r444 : Chain :=
  ⟨⟨1048211218, 46438023168⟩, 18,
    [⟨⟨138036043, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨54532756, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨436262068, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1048211218 46438023168 :=
  path (face J) hinv route12r444 (by decide +kernel)

/-- Row (2,12), `t = 474 + 19683z`: buyer `1118990098 + 46438023168z`. -/
def route12r474 : Chain :=
  ⟨⟨1118990098, 46438023168⟩, 18,
    [⟨⟨31083058, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨93249172, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨116430004, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨931439764, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨248664466, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r474_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1118990098 46438023168 :=
  path (face J) hinv route12r474 (by decide +kernel)

/-- Row (2,12), `t = 478 + 19683z`: buyer `1128427282 + 46438023168z`. -/
def route12r478 : Chain :=
  ⟨⟨1128427282, 46438023168⟩, 18,
    [⟨⟨297198955, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨117411931, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨111449611, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨469647730, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1128427282 46438023168 :=
  path (face J) hinv route12r478 (by decide +kernel)

/-- Row (2,12), `t = 657 + 19683z`: buyer `1550741266 + 46438023168z`. -/
def route12r657 : Chain :=
  ⟨⟨1550741266, 46438023168⟩, 18,
    [⟨⟨645413419, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20169163, 603979776⟩, false, 26, 26⟩,
     ⟨⟨322706548, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1089135154, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1550741266 46438023168 :=
  path (face J) hinv route12r657 (by decide +kernel)

/-- Row (2,12), `t = 658 + 19683z`: buyer `1553100562 + 46438023168z`. -/
def route12r658 : Chain :=
  ⟨⟨1553100562, 46438023168⟩, 18,
    [⟨⟨727194772, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨646395355, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1553100562 46438023168 :=
  path (face J) hinv route12r658 (by decide +kernel)

/-- Row (2,12), `t = 673 + 19683z`: buyer `1588490002 + 46438023168z`. -/
def route12r673 : Chain :=
  ⟨⟨1588490002, 46438023168⟩, 18,
    [⟨⟨313775803, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨30990187, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1487529748, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨330562162, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1588490002 46438023168 :=
  path (face J) hinv route12r673 (by decide +kernel)

/-- Row (2,12), `t = 842 + 19683z`: buyer `1987211026 + 46438023168z`. -/
def route12r842 : Chain :=
  ⟨⟨1987211026, 46438023168⟩, 18,
    [⟨⟨206767675, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨827070706, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r842_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1987211026 46438023168 :=
  path (face J) hinv route12r842 (by decide +kernel)

/-- Row (2,12), `t = 1022 + 19683z`: buyer `2411884306 + 46438023168z`. -/
def route12r1022 : Chain :=
  ⟨⟨2411884306, 46438023168⟩, 18,
    [⟨⟨238210795, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨1003818331, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r1022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2411884306 46438023168 :=
  path (face J) hinv route12r1022 (by decide +kernel)

/-- Row (2,12), `t = 1032 + 19683z`: buyer `2435477266 + 46438023168z`. -/
def route12r1032 : Chain :=
  ⟨⟨2435477266, 46438023168⟩, 18,
    [⟨⟨67652146, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨2027275444, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨126704692, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨570171115, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨541217170, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r1032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2435477266 46438023168 :=
  path (face J) hinv route12r1032 (by decide +kernel)

/-- Row (2,12), `t = 1076 + 19683z`: buyer `2539286290 + 46438023168z`. -/
def route12r1076 : Chain :=
  ⟨⟨2539286290, 46438023168⟩, 18,
    [⟨⟨792631954, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2113685236, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨792631963, 14495514624⟩, true, 29, 29⟩], 18⟩

theorem row12r1076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2539286290 46438023168 :=
  path (face J) hinv route12r1076 (by decide +kernel)

/-- Row (2,12), `t = 1168 + 19683z`: buyer `2756341522 + 46438023168z`. -/
def route12r1168 : Chain :=
  ⟨⟨2756341522, 46438023168⟩, 18,
    [⟨⟨725950027, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2294360596, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨362974996, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨2294360587, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r1168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2756341522 46438023168 :=
  path (face J) hinv route12r1168 (by decide +kernel)

/-- Row (2,12), `t = 1204 + 19683z`: buyer `2841276178 + 46438023168z`. -/
def route12r1204 : Chain :=
  ⟨⟨2841276178, 46438023168⟩, 18,
    [⟨⟨1182529819, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r1204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2841276178 46438023168 :=
  path (face J) hinv route12r1204 (by decide +kernel)

/-- Row (2,12), `t = 1219 + 19683z`: buyer `2876665618 + 46438023168z`. -/
def route12r1219 : Chain :=
  ⟨⟨2876665618, 46438023168⟩, 18,
    [⟨⟨1795888171, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨31568347, 509607936⟩, true, 21, 21⟩,
     ⟨⟨598629394, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2876665618 46438023168 :=
  path (face J) hinv route12r1219 (by decide +kernel)

/-- Row (2,12), `t = 1295 + 19683z`: buyer `3055972114 + 46438023168z`. -/
def route12r1295 : Chain :=
  ⟨⟨3055972114, 46438023168⟩, 18,
    [⟨⟨603648811, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨1271885563, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r1295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3055972114 46438023168 :=
  path (face J) hinv route12r1295 (by decide +kernel)

/-- Row (2,12), `t = 1441 + 19683z`: buyer `3400429330 + 46438023168z`. -/
def route12r1441 : Chain :=
  ⟨⟨3400429330, 46438023168⟩, 18,
    [⟨⟨2869112242, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨796076731, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨850107403, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨1415247643, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1194115186, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨2830495051, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r1441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3400429330 46438023168 :=
  path (face J) hinv route12r1441 (by decide +kernel)

/-- Row (2,12), `t = 1472 + 19683z`: buyer `3473567506 + 46438023168z`. -/
def route12r1472 : Chain :=
  ⟨⟨3473567506, 46438023168⟩, 18,
    [⟨⟨1219798738, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨686136754, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨722843668, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨19059355, 254803968⟩, false, 20, 20⟩,
     ⟨⟨2168531092, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r1472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3473567506 46438023168 :=
  path (face J) hinv route12r1472 (by decide +kernel)

/-- Row (2,12), `t = 1487 + 19683z`: buyer `3508956946 + 46438023168z`. -/
def route12r1487 : Chain :=
  ⟨⟨3508956946, 46438023168⟩, 18,
    [⟨⟨45638011, 603979776⟩, true, 26, 26⟩,
     ⟨⟨16245172, 214990848⟩, true, 15, 15⟩,
     ⟨⟨547656139, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨3285936820, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r1487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3508956946 46438023168 :=
  path (face J) hinv route12r1487 (by decide +kernel)

/-- Row (2,12), `t = 1654 + 19683z`: buyer `3902959378 + 46438023168z`. -/
def route12r1654 : Chain :=
  ⟨⟨3902959378, 46438023168⟩, 18,
    [⟨⟨1027939915, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨342646651, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨3248797204, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25381234, 301989888⟩, false, 25, 25⟩,
     ⟨⟨2436598324, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r1654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3902959378 46438023168 :=
  path (face J) hinv route12r1654 (by decide +kernel)

/-- Row (2,12), `t = 1805 + 19683z`: buyer `4259213074 + 46438023168z`. -/
def route12r1805 : Chain :=
  ⟨⟨4259213074, 46438023168⟩, 18,
    [⟨⟨2021462452, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨2659005748, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3545341003, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r1805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4259213074 46438023168 :=
  path (face J) hinv route12r1805 (by decide +kernel)

/-- Row (2,12), `t = 1943 + 19683z`: buyer `4584795922 + 46438023168z`. -/
def route12r1943 : Chain :=
  ⟨⟨4584795922, 46438023168⟩, 18,
    [⟨⟨905638699, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨3220048306, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨1018843570, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨954088507, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r1943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4584795922 46438023168 :=
  path (face J) hinv route12r1943 (by decide +kernel)

/-- Row (2,12), `t = 2111 + 19683z`: buyer `4981157650 + 46438023168z`. -/
def route12r2111 : Chain :=
  ⟨⟨4981157650, 46438023168⟩, 18,
    [⟨⟨2073141451, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1106923915, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1554856075, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2332284148, 21743271936⟩, false, 28, 28⟩], 18⟩

theorem row12r2111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4981157650 46438023168 :=
  path (face J) hinv route12r2111 (by decide +kernel)

/-- Row (2,12), `t = 2148 + 19683z`: buyer `5068451602 + 46438023168z`. -/
def route12r2148 : Chain :=
  ⟨⟨5068451602, 46438023168⟩, 18,
    [⟨⟨140790322, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨263684116, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨296644555, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨791052148, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1126322578, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r2148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5068451602 46438023168 :=
  path (face J) hinv route12r2148 (by decide +kernel)

/-- Row (2,12), `t = 2185 + 19683z`: buyer `5155745554 + 46438023168z`. -/
def route12r2185 : Chain :=
  ⟨⟨5155745554, 46438023168⟩, 18,
    [⟨⟨2036837746, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1072902187, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨4291608754, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r2185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5155745554 46438023168 :=
  path (face J) hinv route12r2185 (by decide +kernel)

/-- Row (2,12), `t = 2275 + 19683z`: buyer `5368082194 + 46438023168z`. -/
def route12r2275 : Chain :=
  ⟨⟨5368082194, 46438023168⟩, 18,
    [⟨⟨3770175691, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨4468356379, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r2275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5368082194 46438023168 :=
  path (face J) hinv route12r2275 (by decide +kernel)

/-- Row (2,12), `t = 2380 + 19683z`: buyer `5615808274 + 46438023168z`. -/
def route12r2380 : Chain :=
  ⟨⟨5615808274, 46438023168⟩, 18,
    [⟨⟨4674561931, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨438240178, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨1972080820, 16307453952⟩, false, 26, 26⟩], 18⟩

theorem row12r2380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5615808274 46438023168 :=
  path (face J) hinv route12r2380 (by decide +kernel)

/-- Row (2,12), `t = 2401 + 19683z`: buyer `5665353490 + 46438023168z`. -/
def route12r2401 : Chain :=
  ⟨⟨5665353490, 46438023168⟩, 18,
    [⟨⟨4780142002, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨2652639211, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨1178950708, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5305278196, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨157370923, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨994739707, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r2401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5665353490 46438023168 :=
  path (face J) hinv route12r2401 (by decide +kernel)

/-- Row (2,12), `t = 2404 + 19683z`: buyer `5672431378 + 46438023168z`. -/
def route12r2404 : Chain :=
  ⟨⟨5672431378, 46438023168⟩, 18,
    [⟨⟨2655953236, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨295105915, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r2404_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5672431378 46438023168 :=
  path (face J) hinv route12r2404 (by decide +kernel)

/-- Row (2,12), `t = 2448 + 19683z`: buyer `5776240402 + 46438023168z`. -/
def route12r2448 : Chain :=
  ⟨⟨5776240402, 46438023168⟩, 18,
    [⟨⟨676139707, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨4563943435, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1202026132, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨53483707, 429981696⟩, true, 16, 16⟩,
     ⟨⟨2404052299, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2704558834, 21743271936⟩, false, 28, 28⟩], 18⟩

theorem row12r2448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5776240402 46438023168 :=
  path (face J) hinv route12r2448 (by decide +kernel)

/-- Row (2,12), `t = 2457 + 19683z`: buyer `5797474066 + 46438023168z`. -/
def route12r2457 : Chain :=
  ⟨⟨5797474066, 46438023168⟩, 18,
    [⟨⟨603222418, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5429001556, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5429001547, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨4825779355, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r2457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5797474066 46438023168 :=
  path (face J) hinv route12r2457 (by decide +kernel)

/-- Row (2,12), `t = 2458 + 19683z`: buyer `5799833362 + 46438023168z`. -/
def route12r2458 : Chain :=
  ⟨⟨5799833362, 46438023168⟩, 18,
    [⟨⟨1206935803, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r2458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5799833362 46438023168 :=
  path (face J) hinv route12r2458 (by decide +kernel)

/-- Row (2,12), `t = 2472 + 19683z`: buyer `5832863506 + 46438023168z`. -/
def route12r2472 : Chain :=
  ⟨⟨5832863506, 46438023168⟩, 18,
    [⟨⟨606904660, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12001780, 95551488⟩, false, 17, 17⟩,
     ⟨⟨1820713906, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨1296191890, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r2472_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5832863506 46438023168 :=
  path (face J) hinv route12r2472 (by decide +kernel)

/-- Row (2,12), `t = 2534 + 19683z`: buyer `5979139858 + 46438023168z`. -/
def route12r2534 : Chain :=
  ⟨⟨5979139858, 46438023168⟩, 18,
    [⟨⟨2799560683, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨6920299, 53747712⟩, false, 13, 13⟩,
     ⟨⟨349945003, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨911314, 7077888⟩, true, 18, 18⟩,
     ⟨⟨622124596, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r2534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5979139858 46438023168 :=
  path (face J) hinv route12r2534 (by decide +kernel)

/-- Row (2,12), `t = 2599 + 19683z`: buyer `6132494098 + 46438023168z`. -/
def route12r2599 : Chain :=
  ⟨⟨6132494098, 46438023168⟩, 18,
    [⟨⟨717841099, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨18927451, 143327232⟩, true, 16, 16⟩,
     ⟨⟨2552323915, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r2599_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6132494098 46438023168 :=
  path (face J) hinv route12r2599 (by decide +kernel)

/-- Row (2,12), `t = 2821 + 19683z`: buyer `6656257810 + 46438023168z`. -/
def route12r2821 : Chain :=
  ⟨⟨6656257810, 46438023168⟩, 18,
    [⟨⟨657408178, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨5540625307, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r2821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6656257810 46438023168 :=
  path (face J) hinv route12r2821 (by decide +kernel)

/-- Row (2,12), `t = 2836 + 19683z`: buyer `6691647250 + 46438023168z`. -/
def route12r2836 : Chain :=
  ⟨⟨6691647250, 46438023168⟩, 18,
    [⟨⟨5570083243, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r2836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6691647250 46438023168 :=
  path (face J) hinv route12r2836 (by decide +kernel)

/-- Row (2,12), `t = 2872 + 19683z`: buyer `6776581906 + 46438023168z`. -/
def route12r2872 : Chain :=
  ⟨⟨6776581906, 46438023168⟩, 18,
    [⟨⟨6345880075, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨2820391147, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r2872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6776581906 46438023168 :=
  path (face J) hinv route12r2872 (by decide +kernel)

/-- Row (2,12), `t = 2912 + 19683z`: buyer `6870953746 + 46438023168z`. -/
def route12r2912 : Chain :=
  ⟨⟨6870953746, 46438023168⟩, 18,
    [⟨⟨5719336795, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r2912_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6870953746 46438023168 :=
  path (face J) hinv route12r2912 (by decide +kernel)

/-- Row (2,12), `t = 2977 + 19683z`: buyer `7024307986 + 46438023168z`. -/
def route12r2977 : Chain :=
  ⟨⟨7024307986, 46438023168⟩, 18,
    [⟨⟨1461746962, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6577861339, 43486543872⟩, true, 29, 29⟩], 18⟩

theorem row12r2977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7024307986 46438023168 :=
  path (face J) hinv route12r2977 (by decide +kernel)

/-- Row (2,12), `t = 3004 + 19683z`: buyer `7088008978 + 46438023168z`. -/
def route12r3004 : Chain :=
  ⟨⟨7088008978, 46438023168⟩, 18,
    [⟨⟨4978135243, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨1475003035, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r3004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7088008978 46438023168 :=
  path (face J) hinv route12r3004 (by decide +kernel)

/-- Row (2,12), `t = 3236 + 19683z`: buyer `7635365650 + 46438023168z`. -/
def route12r3236 : Chain :=
  ⟨⟨7635365650, 46438023168⟩, 18,
    [⟨⟨2681280667, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3177814123, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r3236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7635365650 46438023168 :=
  path (face J) hinv route12r3236 (by decide +kernel)

/-- Row (2,12), `t = 3598 + 19683z`: buyer `8489430802 + 46438023168z`. -/
def route12r3598 : Chain :=
  ⟨⟨8489430802, 46438023168⟩, 18,
    [⟨⟨1987466194, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨220829554, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨3533273236, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r3598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8489430802 46438023168 :=
  path (face J) hinv route12r3598 (by decide +kernel)

/-- Row (2,12), `t = 3668 + 19683z`: buyer `8654581522 + 46438023168z`. -/
def route12r3668 : Chain :=
  ⟨⟨8654581522, 46438023168⟩, 18,
    [⟨⟨7204016818, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨1801004203, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1801004212, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r3668_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8654581522 46438023168 :=
  path (face J) hinv route12r3668 (by decide +kernel)

/-- Row (2,12), `t = 3674 + 19683z`: buyer `8668737298 + 46438023168z`. -/
def route12r3674 : Chain :=
  ⟨⟨8668737298, 46438023168⟩, 18,
    [⟨⟨1803950002, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1672210, 8957952⟩, false, 12, 12⟩,
     ⟨⟨761041396, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨8117775028, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r3674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8668737298 46438023168 :=
  path (face J) hinv route12r3674 (by decide +kernel)

/-- Row (2,12), `t = 3794 + 19683z`: buyer `8951852818 + 46438023168z`. -/
def route12r3794 : Chain :=
  ⟨⟨8951852818, 46438023168⟩, 18,
    [⟨⟨1862865874, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨663100210, 3439853568⟩, false, 19, 19⟩,
     ⟨⟨2095724107, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2095724116, 10871635968⟩, false, 27, 27⟩], 18⟩

theorem row12r3794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8951852818 46438023168 :=
  path (face J) hinv route12r3794 (by decide +kernel)

/-- Row (2,12), `t = 3928 + 19683z`: buyer `9267998482 + 46438023168z`. -/
def route12r3928 : Chain :=
  ⟨⟨9267998482, 46438023168⟩, 18,
    [⟨⟨3661431499, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨7714621099, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r3928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9267998482 46438023168 :=
  path (face J) hinv route12r3928 (by decide +kernel)

/-- Row (2,12), `t = 4052 + 19683z`: buyer `9560551186 + 46438023168z`. -/
def route12r4052 : Chain :=
  ⟨⟨9560551186, 46438023168⟩, 18,
    [⟨⟨3979070011, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4476453778, 21743271936⟩, false, 28, 28⟩], 18⟩

theorem row12r4052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9560551186 46438023168 :=
  path (face J) hinv route12r4052 (by decide +kernel)

/-- Row (2,12), `t = 4144 + 19683z`: buyer `9777606418 + 46438023168z`. -/
def route12r4144 : Chain :=
  ⟨⟨9777606418, 46438023168⟩, 18,
    [⟨⟨4069407691, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3052055755, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨458325298, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨8138815282, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4069407700, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r4144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9777606418 46438023168 :=
  path (face J) hinv route12r4144 (by decide +kernel)

/-- Row (2,12), `t = 4267 + 19683z`: buyer `10067799826 + 46438023168z`. -/
def route12r4267 : Chain :=
  ⟨⟨10067799826, 46438023168⟩, 18,
    [⟨⟨4190185243, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r4267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10067799826 46438023168 :=
  path (face J) hinv route12r4267 (by decide +kernel)

/-- Row (2,12), `t = 4291 + 19683z`: buyer `10124422930 + 46438023168z`. -/
def route12r4291 : Chain :=
  ⟨⟨10124422930, 46438023168⟩, 18,
    [⟨⟨3999772018, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨2106875755, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨93744658, 429981696⟩, true, 16, 16⟩,
     ⟨⟨8427503188, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r4291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10124422930 46438023168 :=
  path (face J) hinv route12r4291 (by decide +kernel)

/-- Row (2,12), `t = 4331 + 19683z`: buyer `10218794770 + 46438023168z`. -/
def route12r4331 : Chain :=
  ⟨⟨10218794770, 46438023168⟩, 18,
    [⟨⟨1063257211, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨84105307, 382205952⟩, true, 19, 19⟩,
     ⟨⟨9569314900, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r4331_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10218794770 46438023168 :=
  path (face J) hinv route12r4331 (by decide +kernel)

/-- Row (2,12), `t = 4335 + 19683z`: buyer `10228231954 + 46438023168z`. -/
def route12r4335 : Chain :=
  ⟨⟨10228231954, 46438023168⟩, 18,
    [⟨⟨284117554, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨8513913259, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨532119538, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2272940434, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r4335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10228231954 46438023168 :=
  path (face J) hinv route12r4335 (by decide +kernel)

/-- Row (2,12), `t = 4417 + 19683z`: buyer `10421694226 + 46438023168z`. -/
def route12r4417 : Chain :=
  ⟨⟨10421694226, 46438023168⟩, 18,
    [⟨⟨1372404178, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1543954708, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨4337474932, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r4417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10421694226 46438023168 :=
  path (face J) hinv route12r4417 (by decide +kernel)

/-- Row (2,12), `t = 4434 + 19683z`: buyer `10461802258 + 46438023168z`. -/
def route12r4434 : Chain :=
  ⟨⟨10461802258, 46438023168⟩, 18,
    [⟨⟨290605618, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨8708335579, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨918457291, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨3265625908, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2324844946, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r4434_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10461802258 46438023168 :=
  path (face J) hinv route12r4434 (by decide +kernel)

/-- Row (2,12), `t = 4451 + 19683z`: buyer `10501910290 + 46438023168z`. -/
def route12r4451 : Chain :=
  ⟨⟨10501910290, 46438023168⟩, 18,
    [⟨⟨1843956811, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1382967604, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨6556290859, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4370860594, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r4451_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10501910290 46438023168 :=
  path (face J) hinv route12r4451 (by decide +kernel)

/-- Row (2,12), `t = 4568 + 19683z`: buyer `10777947922 + 46438023168z`. -/
def route12r4568 : Chain :=
  ⟨⟨10777947922, 46438023168⟩, 18,
    [⟨⟨4485746539, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2395099531, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1261616212, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2523232468, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6728619826, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r4568_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10777947922 46438023168 :=
  path (face J) hinv route12r4568 (by decide +kernel)

/-- Row (2,12), `t = 4633 + 19683z`: buyer `10931302162 + 46438023168z`. -/
def route12r4633 : Chain :=
  ⟨⟨10931302162, 46438023168⟩, 18,
    [⟨⟨6477808690, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨319891762, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1619452180, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨4549572082, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r4633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10931302162 46438023168 :=
  path (face J) hinv route12r4633 (by decide +kernel)

/-- Row (2,12), `t = 4646 + 19683z`: buyer `10961973010 + 46438023168z`. -/
def route12r4646 : Chain :=
  ⟨⟨10961973010, 46438023168⟩, 18,
    [⟨⟨2566314667, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2281168594, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨10265258674, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r4646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10961973010 46438023168 :=
  path (face J) hinv route12r4646 (by decide +kernel)

/-- Row (2,12), `t = 4805 + 19683z`: buyer `11337101074 + 46438023168z`. -/
def route12r4805 : Chain :=
  ⟨⟨11337101074, 46438023168⟩, 18,
    [⟨⟨9436928500, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2985903163, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r4805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11337101074 46438023168 :=
  path (face J) hinv route12r4805 (by decide +kernel)

/-- Row (2,12), `t = 4813 + 19683z`: buyer `11355975442 + 46438023168z`. -/
def route12r4813 : Chain :=
  ⟨⟨11355975442, 46438023168⟩, 18,
    [⟨⟨4726319707, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r4813_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11355975442 46438023168 :=
  path (face J) hinv route12r4813 (by decide +kernel)

/-- Row (2,12), `t = 4843 + 19683z`: buyer `11426754322 + 46438023168z`. -/
def route12r4843 : Chain :=
  ⟨⟨11426754322, 46438023168⟩, 18,
    [⟨⟨4755777643, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r4843_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11426754322 46438023168 :=
  path (face J) hinv route12r4843 (by decide +kernel)

/-- Row (2,12), `t = 4848 + 19683z`: buyer `11438550802 + 46438023168z`. -/
def route12r4848 : Chain :=
  ⟨⟨11438550802, 46438023168⟩, 18,
    [⟨⟨4518933643, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨953212564, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨904807243, 3673320192⟩, false, 8, 8⟩,
     ⟨⟨4760687314, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨74385739, 301989888⟩, true, 25, 25⟩,
     ⟨⟨55789300, 226492416⟩, false, 23, 23⟩,
     ⟨⟨2541900178, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r4848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11438550802 46438023168 :=
  path (face J) hinv route12r4848 (by decide +kernel)

/-- Row (2,12), `t = 4906 + 19683z`: buyer `11575389970 + 46438023168z`. -/
def route12r4906 : Chain :=
  ⟨⟨11575389970, 46438023168⟩, 18,
    [⟨⟨1806614740, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨451653652, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨762165595, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨4817639314, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r4906_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11575389970 46438023168 :=
  path (face J) hinv route12r4906 (by decide +kernel)

/-- Row (2,12), `t = 4915 + 19683z`: buyer `11596623634 + 46438023168z`. -/
def route12r4915 : Chain :=
  ⟨⟨11596623634, 46438023168⟩, 18,
    [⟨⟨9784651186, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨2714893138, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨11324827, 45349632⟩, false, 8, 8⟩,
     ⟨⟨2413238203, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2413238347, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r4915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11596623634 46438023168 :=
  path (face J) hinv route12r4915 (by decide +kernel)

/-- Row (2,12), `t = 5050 + 19683z`: buyer `11915128594 + 46438023168z`. -/
def route12r5050 : Chain :=
  ⟨⟨11915128594, 46438023168⟩, 18,
    [⟨⟨8368375636, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9918074827, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r5050_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11915128594 46438023168 :=
  path (face J) hinv route12r5050 (by decide +kernel)

/-- Row (2,12), `t = 5114 + 19683z`: buyer `12066123538 + 46438023168z`. -/
def route12r5114 : Chain :=
  ⟨⟨12066123538, 46438023168⟩, 18,
    [⟨⟨5021881003, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7532821522, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r5114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12066123538 46438023168 :=
  path (face J) hinv route12r5114 (by decide +kernel)

/-- Row (2,12), `t = 5133 + 19683z`: buyer `12110950162 + 46438023168z`. -/
def route12r5133 : Chain :=
  ⟨⟨12110950162, 46438023168⟩, 18,
    [⟨⟨10765289035, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2691322228, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨5040537652, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨37379476, 143327232⟩, false, 16, 16⟩,
     ⟨⟨11341209844, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r5133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12110950162 46438023168 :=
  path (face J) hinv route12r5133 (by decide +kernel)

/-- Row (2,12), `t = 5207 + 19683z`: buyer `12285538066 + 46438023168z`. -/
def route12r5207 : Chain :=
  ⟨⟨12285538066, 46438023168⟩, 18,
    [⟨⟨10365922738, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨11504701387, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨119840635, 452984832⟩, false, 24, 24⟩,
     ⟨⟨5113200619, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r5207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12285538066 46438023168 :=
  path (face J) hinv route12r5207 (by decide +kernel)

/-- Row (2,12), `t = 5291 + 19683z`: buyer `12483718930 + 46438023168z`. -/
def route12r5291 : Chain :=
  ⟨⟨12483718930, 46438023168⟩, 18,
    [⟨⟨10533137842, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨10391365684, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1643946580, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨3287893051, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r5291_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12483718930 46438023168 :=
  path (face J) hinv route12r5291 (by decide +kernel)

/-- Row (2,12), `t = 5359 + 19683z`: buyer `12644151058 + 46438023168z`. -/
def route12r5359 : Chain :=
  ⟨⟨12644151058, 46438023168⟩, 18,
    [⟨⟨1665073387, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨370016308, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨657806770, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨986710132, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨370016299, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨5262454171, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r5359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12644151058 46438023168 :=
  path (face J) hinv route12r5359 (by decide +kernel)

/-- Row (2,12), `t = 5406 + 19683z`: buyer `12755037970 + 46438023168z`. -/
def route12r5406 : Chain :=
  ⟨⟨12755037970, 46438023168⟩, 18,
    [⟨⟨354306610, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨10617210091, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4479135508, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5308604884, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2834452882, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r5406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12755037970 46438023168 :=
  path (face J) hinv route12r5406 (by decide +kernel)

/-- Row (2,12), `t = 5414 + 19683z`: buyer `12773912338 + 46438023168z`. -/
def route12r5414 : Chain :=
  ⟨⟨12773912338, 46438023168⟩, 18,
    [⟨⟨6728645179, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨10632920779, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r5414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12773912338 46438023168 :=
  path (face J) hinv route12r5414 (by decide +kernel)

/-- Row (2,12), `t = 5534 + 19683z`: buyer `13057027858 + 46438023168z`. -/
def route12r5534 : Chain :=
  ⟨⟨13057027858, 46438023168⟩, 18,
    [⟨⟨10868584276, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3778075, 13436928⟩, false, 11, 11⟩,
     ⟨⟨3438887995, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r5534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13057027858 46438023168 :=
  path (face J) hinv route12r5534 (by decide +kernel)

/-- Row (2,12), `t = 5596 + 19683z`: buyer `13203304210 + 46438023168z`. -/
def route12r5596 : Chain :=
  ⟨⟨13203304210, 46438023168⟩, 18,
    [⟨⟨8242757812, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨10990343755, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r5596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13203304210 46438023168 :=
  path (face J) hinv route12r5596 (by decide +kernel)

/-- Row (2,12), `t = 5725 + 19683z`: buyer `13507653394 + 46438023168z`. -/
def route12r5725 : Chain :=
  ⟨⟨13507653394, 46438023168⟩, 18,
    [⟨⟨11397082546, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨1405460251, 4831838208⟩, true, 29, 29⟩], 18⟩

theorem row12r5725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13507653394 46438023168 :=
  path (face J) hinv route12r5725 (by decide +kernel)

/-- Row (2,12), `t = 5884 + 19683z`: buyer `13882781458 + 46438023168z`. -/
def route12r5884 : Chain :=
  ⟨⟨13882781458, 46438023168⟩, 18,
    [⟨⟨11555936155, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r5884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13882781458 46438023168 :=
  path (face J) hinv route12r5884 (by decide +kernel)

/-- Row (2,12), `t = 6020 + 19683z`: buyer `14203645714 + 46438023168z`. -/
def route12r6020 : Chain :=
  ⟨⟨14203645714, 46438023168⟩, 18,
    [⟨⟨11823021460, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨831306196, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨3740877883, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r6020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14203645714 46438023168 :=
  path (face J) hinv route12r6020 (by decide +kernel)

/-- Row (2,12), `t = 6098 + 19683z`: buyer `14387670802 + 46438023168z`. -/
def route12r6098 : Chain :=
  ⟨⟨14387670802, 46438023168⟩, 18,
    [⟨⟨947336347, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨2526230260, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨2994050683, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r6098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14387670802 46438023168 :=
  path (face J) hinv route12r6098 (by decide +kernel)

/-- Row (2,12), `t = 6248 + 19683z`: buyer `14741565202 + 46438023168z`. -/
def route12r6248 : Chain :=
  ⟨⟨14741565202, 46438023168⟩, 18,
    [⟨⟨6902314930, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3451157362, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨12270782107, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r6248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14741565202 46438023168 :=
  path (face J) hinv route12r6248 (by decide +kernel)

/-- Row (2,12), `t = 6263 + 19683z`: buyer `14776954642 + 46438023168z`. -/
def route12r6263 : Chain :=
  ⟨⟨14776954642, 46438023168⟩, 18,
    [⟨⟨1537530004, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨768764971, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨3891872827, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r6263_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14776954642 46438023168 :=
  path (face J) hinv route12r6263 (by decide +kernel)

/-- Row (2,12), `t = 6323 + 19683z`: buyer `14918512402 + 46438023168z`. -/
def route12r6323 : Chain :=
  ⟨⟨14918512402, 46438023168⟩, 18,
    [⟨⟨982288882, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨12418071796, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r6323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14918512402 46438023168 :=
  path (face J) hinv route12r6323 (by decide +kernel)

/-- Row (2,12), `t = 6339 + 19683z`: buyer `14956261138 + 46438023168z`. -/
def route12r6339 : Chain :=
  ⟨⟨14956261138, 46438023168⟩, 18,
    [⟨⟨13294454347, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨12449493595, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r6339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14956261138 46438023168 :=
  path (face J) hinv route12r6339 (by decide +kernel)

/-- Row (2,12), `t = 6431 + 19683z`: buyer `15173316370 + 46438023168z`. -/
def route12r6431 : Chain :=
  ⟨⟨15173316370, 46438023168⟩, 18,
    [⟨⟨3157542235, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨374649787, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨12630168946, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r6431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15173316370 46438023168 :=
  path (face J) hinv route12r6431 (by decide +kernel)

/-- Row (2,12), `t = 6481 + 19683z`: buyer `15291281170 + 46438023168z`. -/
def route12r6481 : Chain :=
  ⟨⟨15291281170, 46438023168⟩, 18,
    [⟨⟨14319407323, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨62927083, 191102976⟩, true, 18, 18⟩,
     ⟨⟨6364181035, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r6481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15291281170 46438023168 :=
  path (face J) hinv route12r6481 (by decide +kernel)

/-- Row (2,12), `t = 6737 + 19683z`: buyer `15895260946 + 46438023168z`. -/
def route12r6737 : Chain :=
  ⟨⟨15895260946, 46438023168⟩, 18,
    [⟨⟨3307777714, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14884999732, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r6737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15895260946 46438023168 :=
  path (face J) hinv route12r6737 (by decide +kernel)

/-- Row (2,12), `t = 6794 + 19683z`: buyer `16029740818 + 46438023168z`. -/
def route12r6794 : Chain :=
  ⟨⟨16029740818, 46438023168⟩, 18,
    [⟨⟨13343051035, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r6794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16029740818 46438023168 :=
  path (face J) hinv route12r6794 (by decide +kernel)

/-- Row (2,12), `t = 6837 + 19683z`: buyer `16131190546 + 46438023168z`. -/
def route12r6837 : Chain :=
  ⟨⟨16131190546, 46438023168⟩, 18,
    [⟨⟨448088626, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨6713748667, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3584709010, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r6837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16131190546 46438023168 :=
  path (face J) hinv route12r6837 (by decide +kernel)

/-- Row (2,12), `t = 6976 + 19683z`: buyer `16459132690 + 46438023168z`. -/
def route12r6976 : Chain :=
  ⟨⟨16459132690, 46438023168⟩, 18,
    [⟨⟨13700474011, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r6976_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16459132690 46438023168 :=
  path (face J) hinv route12r6976 (by decide +kernel)

/-- Row (2,12), `t = 6977 + 19683z`: buyer `16461491986 + 46438023168z`. -/
def route12r6977 : Chain :=
  ⟨⟨16461491986, 46438023168⟩, 18,
    [⟨⟨3425609467, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨5138414002, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨6851218987, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13702437874, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r6977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16461491986 46438023168 :=
  path (face J) hinv route12r6977 (by decide +kernel)

/-- Row (2,12), `t = 7021 + 19683z`: buyer `16565301010 + 46438023168z`. -/
def route12r7021 : Chain :=
  ⟨⟨16565301010, 46438023168⟩, 18,
    [⟨⟨13788847819, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r7021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16565301010 46438023168 :=
  path (face J) hinv route12r7021 (by decide +kernel)

/-- Row (2,12), `t = 7027 + 19683z`: buyer `16579456786 + 46438023168z`. -/
def route12r7027 : Chain :=
  ⟨⟨16579456786, 46438023168⟩, 18,
    [⟨⟨15525709867, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6900315499, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r7027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16579456786 46438023168 :=
  path (face J) hinv route12r7027 (by decide +kernel)

/-- Row (2,12), `t = 7030 + 19683z`: buyer `16586534674 + 46438023168z`. -/
def route12r7030 : Chain :=
  ⟨⟨16586534674, 46438023168⟩, 18,
    [⟨⟨15532337908, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨1725815323, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r7030_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16586534674 46438023168 :=
  path (face J) hinv route12r7030 (by decide +kernel)

/-- Row (2,12), `t = 7035 + 19683z`: buyer `16598331154 + 46438023168z`. -/
def route12r7035 : Chain :=
  ⟨⟨16598331154, 46438023168⟩, 18,
    [⟨⟨6557365387, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨2766388555, 7739670528⟩, false, 17, 17⟩,
     ⟨⟨13816342036, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4371577012, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨13816342324, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨102458827, 286654464⟩, true, 17, 17⟩,
     ⟨⟨3688518034, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r7035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16598331154 46438023168 :=
  path (face J) hinv route12r7035 (by decide +kernel)

/-- Row (2,12), `t = 7051 + 19683z`: buyer `16636079890 + 46438023168z`. -/
def route12r7051 : Chain :=
  ⟨⟨16636079890, 46438023168⟩, 18,
    [⟨⟨13847763700, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3461940658, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5192911387, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r7051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16636079890 46438023168 :=
  path (face J) hinv route12r7051 (by decide +kernel)

/-- Row (2,12), `t = 7264 + 19683z`: buyer `17138609938 + 46438023168z`. -/
def route12r7264 : Chain :=
  ⟨⟨17138609938, 46438023168⟩, 18,
    [⟨⟨14266066411, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r7264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17138609938 46438023168 :=
  path (face J) hinv route12r7264 (by decide +kernel)

/-- Row (2,12), `t = 7277 + 19683z`: buyer `17169280786 + 46438023168z`. -/
def route12r7277 : Chain :=
  ⟨⟨17169280786, 46438023168⟩, 18,
    [⟨⟨14486580658, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨4019511547, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨2679674356, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨83739826, 226492416⟩, true, 23, 23⟩,
     ⟨⟨1004878036, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨3572899156, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r7277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17169280786 46438023168 :=
  path (face J) hinv route12r7277 (by decide +kernel)

/-- Row (2,12), `t = 7324 + 19683z`: buyer `17280167698 + 46438023168z`. -/
def route12r7324 : Chain :=
  ⟨⟨17280167698, 46438023168⟩, 18,
    [⟨⟨6068207035, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨168561298, 452984832⟩, true, 24, 24⟩,
     ⟨⟨14383898164, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17280167698 46438023168 :=
  path (face J) hinv route12r7324 (by decide +kernel)

/-- Row (2,12), `t = 7394 + 19683z`: buyer `17445318418 + 46438023168z`. -/
def route12r7394 : Chain :=
  ⟨⟨17445318418, 46438023168⟩, 18,
    [⟨⟨14719487410, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨16336539595, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6126202324, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨5445513172, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨1815171067, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r7394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17445318418 46438023168 :=
  path (face J) hinv route12r7394 (by decide +kernel)

/-- Row (2,12), `t = 7421 + 19683z`: buyer `17509019410 + 46438023168z`. -/
def route12r7421 : Chain :=
  ⟨⟨17509019410, 46438023168⟩, 18,
    [⟨⟨1729285867, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨7287196411, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r7421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17509019410 46438023168 :=
  path (face J) hinv route12r7421 (by decide +kernel)

/-- Row (2,12), `t = 7483 + 19683z`: buyer `17655295762 + 46438023168z`. -/
def route12r7483 : Chain :=
  ⟨⟨17655295762, 46438023168⟩, 18,
    [⟨⟨14896655794, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨7348076146, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4133292850, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6199939252, 16307453952⟩, false, 26, 26⟩], 18⟩

theorem row12r7483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17655295762 46438023168 :=
  path (face J) hinv route12r7483 (by decide +kernel)

/-- Row (2,12), `t = 7540 + 19683z`: buyer `17789775634 + 46438023168z`. -/
def route12r7540 : Chain :=
  ⟨⟨17789775634, 46438023168⟩, 18,
    [⟨⟨5271044626, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨7404046219, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨54906715, 143327232⟩, true, 16, 16⟩,
     ⟨⟨3123582004, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r7540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17789775634 46438023168 :=
  path (face J) hinv route12r7540 (by decide +kernel)

/-- Row (2,12), `t = 7628 + 19683z`: buyer `17997393682 + 46438023168z`. -/
def route12r7628 : Chain :=
  ⟨⟨17997393682, 46438023168⟩, 18,
    [⟨⟨14980912363, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17997393682 46438023168 :=
  path (face J) hinv route12r7628 (by decide +kernel)

/-- Row (2,12), `t = 7694 + 19683z`: buyer `18153107218 + 46438023168z`. -/
def route12r7694 : Chain :=
  ⟨⟨18153107218, 46438023168⟩, 18,
    [⟨⟨3585798955, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨7555263643, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r7694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18153107218 46438023168 :=
  path (face J) hinv route12r7694 (by decide +kernel)

/-- Row (2,12), `t = 7840 + 19683z`: buyer `18497564434 + 46438023168z`. -/
def route12r7840 : Chain :=
  ⟨⟨18497564434, 46438023168⟩, 18,
    [⟨⟨9743573035, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨240582034, 603979776⟩, true, 26, 26⟩,
     ⟨⟨15397251211, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r7840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18497564434 46438023168 :=
  path (face J) hinv route12r7840 (by decide +kernel)

/-- Row (2,12), `t = 7844 + 19683z`: buyer `18507001618 + 46438023168z`. -/
def route12r7844 : Chain :=
  ⟨⟨18507001618, 46438023168⟩, 18,
    [⟨⟨9748544059, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4332686194, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨8665372459, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨867515698, 2176782336⟩, true, 12, 12⟩,
     ⟨⟨342722251, 859963392⟩, true, 17, 17⟩,
     ⟨⟨7702553332, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r7844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18507001618 46438023168 :=
  path (face J) hinv route12r7844 (by decide +kernel)

/-- Row (2,12), `t = 7876 + 19683z`: buyer `18582499090 + 46438023168z`. -/
def route12r7876 : Chain :=
  ⟨⟨18582499090, 46438023168⟩, 18,
    [⟨⟨15678983602, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨2447078068, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨25490395, 63700992⟩, false, 18, 18⟩,
     ⟨⟨7733975131, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r7876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18582499090 46438023168 :=
  path (face J) hinv route12r7876 (by decide +kernel)

/-- Row (2,12), `t = 7900 + 19683z`: buyer `18639122194 + 46438023168z`. -/
def route12r7900 : Chain :=
  ⟨⟨18639122194, 46438023168⟩, 18,
    [⟨⟨11045405746, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨18202267, 45349632⟩, false, 8, 8⟩,
     ⟨⟨2181808468, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨15515082964, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18639122194 46438023168 :=
  path (face J) hinv route12r7900 (by decide +kernel)

/-- Row (2,12), `t = 7947 + 19683z`: buyer `18750009106 + 46438023168z`. -/
def route12r7947 : Chain :=
  ⟨⟨18750009106, 46438023168⟩, 18,
    [⟨⟨15820320178, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨3901846123, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13168730674, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r7947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18750009106 46438023168 :=
  path (face J) hinv route12r7947 (by decide +kernel)

/-- Row (2,12), `t = 7991 + 19683z`: buyer `18853818130 + 46438023168z`. -/
def route12r7991 : Chain :=
  ⟨⟨18853818130, 46438023168⟩, 18,
    [⟨⟨8827759378, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨980862130, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨15693794452, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18853818130 46438023168 :=
  path (face J) hinv route12r7991 (by decide +kernel)

/-- Row (2,12), `t = 7992 + 19683z`: buyer `18856177426 + 46438023168z`. -/
def route12r7992 : Chain :=
  ⟨⟨18856177426, 46438023168⟩, 18,
    [⟨⟨15695758315, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r7992_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18856177426 46438023168 :=
  path (face J) hinv route12r7992 (by decide +kernel)

/-- Row (2,12), `t = 8026 + 19683z`: buyer `18936393490 + 46438023168z`. -/
def route12r8026 : Chain :=
  ⟨⟨18936393490, 46438023168⟩, 18,
    [⟨⟨7881264811, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨985158100, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7881264820, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r8026_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18936393490 46438023168 :=
  path (face J) hinv route12r8026 (by decide +kernel)

/-- Row (2,12), `t = 8058 + 19683z`: buyer `19011890962 + 46438023168z`. -/
def route12r8058 : Chain :=
  ⟨⟨19011890962, 46438023168⟩, 18,
    [⟨⟨16899458635, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨7912686619, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r8058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19011890962 46438023168 :=
  path (face J) hinv route12r8058 (by decide +kernel)

/-- Row (2,12), `t = 8173 + 19683z`: buyer `19283210002 + 46438023168z`. -/
def route12r8173 : Chain :=
  ⟨⟨19283210002, 46438023168⟩, 18,
    [⟨⟨16270208434, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨16051217419, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16051217428, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r8173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19283210002 46438023168 :=
  path (face J) hinv route12r8173 (by decide +kernel)

/-- Row (2,12), `t = 8215 + 19683z`: buyer `19382300434 + 46438023168z`. -/
def route12r8215 : Chain :=
  ⟨⟨19382300434, 46438023168⟩, 18,
    [⟨⟨5104803403, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1701601147, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨283600180, 679477248⟩, true, 23, 23⟩,
     ⟨⟨2016712459, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨12100274740, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r8215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19382300434 46438023168 :=
  path (face J) hinv route12r8215 (by decide +kernel)

/-- Row (2,12), `t = 8264 + 19683z`: buyer `19497905938 + 46438023168z`. -/
def route12r8264 : Chain :=
  ⟨⟨19497905938, 46438023168⟩, 18,
    [⟨⟨10270501876, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨913964338, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨6086223307, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨16229928916, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r8264_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19497905938 46438023168 :=
  path (face J) hinv route12r8264 (by decide +kernel)

/-- Row (2,12), `t = 8269 + 19683z`: buyer `19509702418 + 46438023168z`. -/
def route12r8269 : Chain :=
  ⟨⟨19509702418, 46438023168⟩, 18,
    [⟨⟨8119874107, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2029968523, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨3425571892, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r8269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19509702418 46438023168 :=
  path (face J) hinv route12r8269 (by decide +kernel)

/-- Row (2,12), `t = 8355 + 19683z`: buyer `19712601874 + 46438023168z`. -/
def route12r8355 : Chain :=
  ⟨⟨19712601874, 46438023168⟩, 18,
    [⟨⟨17522312779, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨19250587, 45349632⟩, false, 8, 8⟩,
     ⟨⟨432649684, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨16408640404, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r8355_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19712601874 46438023168 :=
  path (face J) hinv route12r8355 (by decide +kernel)

/-- Row (2,12), `t = 8446 + 19683z`: buyer `19927297810 + 46438023168z`. -/
def route12r8446 : Chain :=
  ⟨⟨19927297810, 46438023168⟩, 18,
    [⟨⟨4665192715, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨5248341874, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨8856576946, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨6997789243, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨16587351892, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r8446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19927297810 46438023168 :=
  path (face J) hinv route12r8446 (by decide +kernel)

/-- Row (2,12), `t = 8450 + 19683z`: buyer `19936734994 + 46438023168z`. -/
def route12r8450 : Chain :=
  ⟨⟨19936734994, 46438023168⟩, 18,
    [⟨⟨8297603668, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4148801803, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5250827323, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r8450_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19936734994 46438023168 :=
  path (face J) hinv route12r8450 (by decide +kernel)

/-- Row (2,12), `t = 8452 + 19683z`: buyer `19941453586 + 46438023168z`. -/
def route12r8452 : Chain :=
  ⟨⟨19941453586, 46438023168⟩, 18,
    [⟨⟨8299567531, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r8452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19941453586 46438023168 :=
  path (face J) hinv route12r8452 (by decide +kernel)

/-- Row (2,12), `t = 8709 + 19683z`: buyer `20547792658 + 46438023168z`. -/
def route12r8709 : Chain :=
  ⟨⟨20547792658, 46438023168⟩, 18,
    [⟨⟨570772018, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨19241828884, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨534495250, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨50108923, 113246208⟩, false, 22, 22⟩,
     ⟨⟨1068990427, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨4566176146, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r8709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20547792658 46438023168 :=
  path (face J) hinv route12r8709 (by decide +kernel)

/-- Row (2,12), `t = 8936 + 19683z`: buyer `21083352850 + 46438023168z`. -/
def route12r8936 : Chain :=
  ⟨⟨21083352850, 46438023168⟩, 18,
    [⟨⟨8774822260, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2776408660, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨5552817211, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r8936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21083352850 46438023168 :=
  path (face J) hinv route12r8936 (by decide +kernel)

/-- Row (2,12), `t = 8962 + 19683z`: buyer `21144694546 + 46438023168z`. -/
def route12r8962 : Chain :=
  ⟨⟨21144694546, 46438023168⟩, 18,
    [⟨⟨17840836018, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨9900396523, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2200088107, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨6265094644, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨1100044027, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3712648699, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r8962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21144694546 46438023168 :=
  path (face J) hinv route12r8962 (by decide +kernel)

/-- Row (2,12), `t = 8983 + 19683z`: buyer `21194239762 + 46438023168z`. -/
def route12r8983 : Chain :=
  ⟨⟨21194239762, 46438023168⟩, 18,
    [⟨⟨13231459531, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2093258251, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨4410486514, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r8983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21194239762 46438023168 :=
  path (face J) hinv route12r8983 (by decide +kernel)

/-- Row (2,12), `t = 9033 + 19683z`: buyer `21312204562 + 46438023168z`. -/
def route12r9033 : Chain :=
  ⟨⟨21312204562, 46438023168⟩, 18,
    [⟨⟨592005682, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨3157363675, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨554379355, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨7484121307, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨4736045458, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r9033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21312204562 46438023168 :=
  path (face J) hinv route12r9033 (by decide +kernel)

/-- Row (2,12), `t = 9059 + 19683z`: buyer `21373546258 + 46438023168z`. -/
def route12r9059 : Chain :=
  ⟨⟨21373546258, 46438023168⟩, 18,
    [⟨⟨8895599794, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨8895599803, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r9059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21373546258 46438023168 :=
  path (face J) hinv route12r9059 (by decide +kernel)

/-- Row (2,12), `t = 9061 + 19683z`: buyer `21378264850 + 46438023168z`. -/
def route12r9061 : Chain :=
  ⟨⟨21378264850, 46438023168⟩, 18,
    [⟨⟨12668601394, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2224390834, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3167150356, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨8897563666, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r9061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21378264850 46438023168 :=
  path (face J) hinv route12r9061 (by decide +kernel)

/-- Row (2,12), `t = 9143 + 19683z`: buyer `21571727122 + 46438023168z`. -/
def route12r9143 : Chain :=
  ⟨⟨21571727122, 46438023168⟩, 18,
    [⟨⟨17956164043, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20200684564, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r9143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21571727122 46438023168 :=
  path (face J) hinv route12r9143 (by decide +kernel)

/-- Row (2,12), `t = 9179 + 19683z`: buyer `21656661778 + 46438023168z`. -/
def route12r9179 : Chain :=
  ⟨⟨21656661778, 46438023168⟩, 18,
    [⟨⟨18272808370, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨9013431547, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨20280220948, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6266395, 13436928⟩, false, 11, 11⟩,
     ⟨⟨5703812155, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r9179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21656661778 46438023168 :=
  path (face J) hinv route12r9179 (by decide +kernel)

/-- Row (2,12), `t = 9205 + 19683z`: buyer `21718003474 + 46438023168z`. -/
def route12r9205 : Chain :=
  ⟨⟨21718003474, 46438023168⟩, 18,
    [⟨⟨18324565426, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨7626623986, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨18077923531, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r9205_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21718003474 46438023168 :=
  path (face J) hinv route12r9205 (by decide +kernel)

/-- Row (2,12), `t = 9217 + 19683z`: buyer `21746315026 + 46438023168z`. -/
def route12r9217 : Chain :=
  ⟨⟨21746315026, 46438023168⟩, 18,
    [⟨⟨18348453298, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨4525372468, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11454849172, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨6788058706, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r9217_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21746315026 46438023168 :=
  path (face J) hinv route12r9217 (by decide +kernel)

/-- Row (2,12), `t = 9507 + 19683z`: buyer `22430510866 + 46438023168z`. -/
def route12r9507 : Chain :=
  ⟨⟨22430510866, 46438023168⟩, 18,
    [⟨⟨18671009995, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨21004886260, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r9507_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22430510866 46438023168 :=
  path (face J) hinv route12r9507 (by decide +kernel)

/-- Row (2,12), `t = 9538 + 19683z`: buyer `22503649042 + 46438023168z`. -/
def route12r9538 : Chain :=
  ⟨⟨22503649042, 46438023168⟩, 18,
    [⟨⟨18731889739, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4682972539, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨17780661298, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨3560147668, 7346640384⟩, true, 9, 9⟩,
     ⟨⟨21073375963, 43486543872⟩, true, 29, 29⟩], 18⟩

theorem row12r9538_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22503649042 46438023168 :=
  path (face J) hinv route12r9538 (by decide +kernel)

/-- Row (2,12), `t = 9707 + 19683z`: buyer `22902370066 + 46438023168z`. -/
def route12r9707 : Chain :=
  ⟨⟨22902370066, 46438023168⟩, 18,
    [⟨⟨4021266619, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨5089415563, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨1073548594, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨1005316651, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨670211083, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨22365595, 45349632⟩, true, 8, 8⟩,
     ⟨⟨4765945627, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r9707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22902370066 46438023168 :=
  path (face J) hinv route12r9707 (by decide +kernel)

/-- Row (2,12), `t = 9751 + 19683z`: buyer `23006179090 + 46438023168z`. -/
def route12r9751 : Chain :=
  ⟨⟨23006179090, 46438023168⟩, 18,
    [⟨⟨10918948276, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨14362644340, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨19150192459, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r9751_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23006179090 46438023168 :=
  path (face J) hinv route12r9751 (by decide +kernel)

/-- Row (2,12), `t = 9766 + 19683z`: buyer `23041568530 + 46438023168z`. -/
def route12r9766 : Chain :=
  ⟨⟨23041568530, 46438023168⟩, 18,
    [⟨⟨19179650395, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r9766_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23041568530 46438023168 :=
  path (face J) hinv route12r9766 (by decide +kernel)

/-- Row (2,12), `t = 9908 + 19683z`: buyer `23376588562 + 46438023168z`. -/
def route12r9908 : Chain :=
  ⟨⟨23376588562, 46438023168⟩, 18,
    [⟨⟨9729259435, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6156796987, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r9908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23376588562 46438023168 :=
  path (face J) hinv route12r9908 (by decide +kernel)

/-- Row (2,12), `t = 10039 + 19683z`: buyer `23685656338 + 46438023168z`. -/
def route12r10039 : Chain :=
  ⟨⟨23685656338, 46438023168⟩, 18,
    [⟨⟨19984772530, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨2464473106, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3696709492, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨14786837938, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨19715784859, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r10039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23685656338 46438023168 :=
  path (face J) hinv route12r10039 (by decide +kernel)

/-- Row (2,12), `t = 10071 + 19683z`: buyer `23761153810 + 46438023168z`. -/
def route12r10071 : Chain :=
  ⟨⟨23761153810, 46438023168⟩, 18,
    [⟨⟨20048473522, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨5562739252, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨19778628466, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8344108882, 16307453952⟩, false, 26, 26⟩], 18⟩

theorem row12r10071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23761153810 46438023168 :=
  path (face J) hinv route12r10071 (by decide +kernel)

/-- Row (2,12), `t = 10114 + 19683z`: buyer `23862603538 + 46438023168z`. -/
def route12r10114 : Chain :=
  ⟨⟨23862603538, 46438023168⟩, 18,
    [⟨⟨14140802098, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨29096299, 56623104⟩, true, 21, 21⟩,
     ⟨⟨3535200532, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨19863074548, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23862603538 46438023168 :=
  path (face J) hinv route12r10114 (by decide +kernel)

/-- Row (2,12), `t = 10153 + 19683z`: buyer `23954616082 + 46438023168z`. -/
def route12r10153 : Chain :=
  ⟨⟨23954616082, 46438023168⟩, 18,
    [⟨⟨3738687220, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1246229074, 2415919104⟩, false, 28, 28⟩], 18⟩

theorem row12r10153_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23954616082 46438023168 :=
  path (face J) hinv route12r10153 (by decide +kernel)

/-- Row (2,12), `t = 10222 + 19683z`: buyer `24117407506 + 46438023168z`. -/
def route12r10222 : Chain :=
  ⟨⟨24117407506, 46438023168⟩, 18,
    [⟨⟨14291797042, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2823070987, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨3572949268, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨20075171698, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24117407506 46438023168 :=
  path (face J) hinv route12r10222 (by decide +kernel)

/-- Row (2,12), `t = 10296 + 19683z`: buyer `24291995410 + 46438023168z`. -/
def route12r10296 : Chain :=
  ⟨⟨24291995410, 46438023168⟩, 18,
    [⟨⟨20496371122, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨17061044779, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2024332948, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨2699110603, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨20220497524, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24291995410 46438023168 :=
  path (face J) hinv route12r10296 (by decide +kernel)

/-- Row (2,12), `t = 10309 + 19683z`: buyer `24322666258 + 46438023168z`. -/
def route12r10309 : Chain :=
  ⟨⟨24322666258, 46438023168⟩, 18,
    [⟨⟨20522249650, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨5061506932, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨22776781204, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r10309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24322666258 46438023168 :=
  path (face J) hinv route12r10309 (by decide +kernel)

/-- Row (2,12), `t = 10312 + 19683z`: buyer `24329744146 + 46438023168z`. -/
def route12r10312 : Chain :=
  ⟨⟨24329744146, 46438023168⟩, 18,
    [⟨⟨22783409236, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨949308715, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨20251919323, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24329744146 46438023168 :=
  path (face J) hinv route12r10312 (by decide +kernel)

/-- Row (2,12), `t = 10313 + 19683z`: buyer `24332103442 + 46438023168z`. -/
def route12r10313 : Chain :=
  ⟨⟨24332103442, 46438023168⟩, 18,
    [⟨⟨12816910450, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨5063470795, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨20253883186, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24332103442 46438023168 :=
  path (face J) hinv route12r10313 (by decide +kernel)

/-- Row (2,12), `t = 10387 + 19683z`: buyer `24506691346 + 46438023168z`. -/
def route12r10387 : Chain :=
  ⟨⟨24506691346, 46438023168⟩, 18,
    [⟨⟨20677520818, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨20399209003, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20399209012, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24506691346 46438023168 :=
  path (face J) hinv route12r10387 (by decide +kernel)

/-- Row (2,12), `t = 10528 + 19683z`: buyer `24839352082 + 46438023168z`. -/
def route12r10528 : Chain :=
  ⟨⟨24839352082, 46438023168⟩, 18,
    [⟨⟨5169028402, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨23260627828, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r10528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24839352082 46438023168 :=
  path (face J) hinv route12r10528 (by decide +kernel)

/-- Row (2,12), `t = 10569 + 19683z`: buyer `24936083218 + 46438023168z`. -/
def route12r10569 : Chain :=
  ⟨⟨24936083218, 46438023168⟩, 18,
    [⟨⟨3891868498, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨20756631988, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24936083218 46438023168 :=
  path (face J) hinv route12r10569 (by decide +kernel)

/-- Row (2,12), `t = 10586 + 19683z`: buyer `24976191250 + 46438023168z`. -/
def route12r10586 : Chain :=
  ⟨⟨24976191250, 46438023168⟩, 18,
    [⟨⟨5197504411, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨162422011, 301989888⟩, true, 25, 25⟩,
     ⟨⟨20790017650, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24976191250 46438023168 :=
  path (face J) hinv route12r10586 (by decide +kernel)

/-- Row (2,12), `t = 10636 + 19683z`: buyer `25094156050 + 46438023168z`. -/
def route12r10636 : Chain :=
  ⟨⟨25094156050, 46438023168⟩, 18,
    [⟨⟨4956870331, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨10444105387, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r10636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25094156050 46438023168 :=
  path (face J) hinv route12r10636 (by decide +kernel)

/-- Row (2,12), `t = 10666 + 19683z`: buyer `25164934930 + 46438023168z`. -/
def route12r10666 : Chain :=
  ⟨⟨25164934930, 46438023168⟩, 18,
    [⟨⟨10473563323, 19327352832⟩, true, 31, 31⟩], 18⟩

theorem row12r10666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25164934930 46438023168 :=
  path (face J) hinv route12r10666 (by decide +kernel)

/-- Row (2,12), `t = 10691 + 19683z`: buyer `25223917330 + 46438023168z`. -/
def route12r10691 : Chain :=
  ⟨⟨25223917330, 46438023168⟩, 18,
    [⟨⟨20996223211, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r10691_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25223917330 46438023168 :=
  path (face J) hinv route12r10691 (by decide +kernel)

/-- Row (2,12), `t = 10858 + 19683z`: buyer `25617919762 + 46438023168z`. -/
def route12r10858 : Chain :=
  ⟨⟨25617919762, 46438023168⟩, 18,
    [⟨⟨21324188251, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r10858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25617919762 46438023168 :=
  path (face J) hinv route12r10858 (by decide +kernel)

/-- Row (2,12), `t = 10859 + 19683z`: buyer `25620279058 + 46438023168z`. -/
def route12r10859 : Chain :=
  ⟨⟨25620279058, 46438023168⟩, 18,
    [⟨⟨5331538027, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12810139570, 23219011584⟩, false, 17, 17⟩,
     ⟨⟨10121591755, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨23991921172, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨11995960564, 21743271936⟩, false, 28, 28⟩], 18⟩

theorem row12r10859_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25620279058 46438023168 :=
  path (face J) hinv route12r10859 (by decide +kernel)

/-- Row (2,12), `t = 10995 + 19683z`: buyer `25941143314 + 46438023168z`. -/
def route12r10995 : Chain :=
  ⟨⟨25941143314, 46438023168⟩, 18,
    [⟨⟨2699154676, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2277411787, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨8097464116, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨5764698514, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r10995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25941143314 46438023168 :=
  path (face J) hinv route12r10995 (by decide +kernel)

/-- Row (2,12), `t = 11027 + 19683z`: buyer `26016640786 + 46438023168z`. -/
def route12r11027 : Chain :=
  ⟨⟨26016640786, 46438023168⟩, 18,
    [⟨⟨10828040500, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨380673298, 679477248⟩, false, 23, 23⟩,
     ⟨⟨3045386386, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨18272318356, 32614907904⟩, false, 27, 27⟩], 18⟩

theorem row12r11027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26016640786 46438023168 :=
  path (face J) hinv route12r11027 (by decide +kernel)

/-- Row (2,12), `t = 11055 + 19683z`: buyer `26082701074 + 46438023168z`. -/
def route12r11055 : Chain :=
  ⟨⟨26082701074, 46438023168⟩, 18,
    [⟨⟨23184623179, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21711069163, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r11055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26082701074 46438023168 :=
  path (face J) hinv route12r11055 (by decide +kernel)

/-- Row (2,12), `t = 11068 + 19683z`: buyer `26113371922 + 46438023168z`. -/
def route12r11068 : Chain :=
  ⟨⟨26113371922, 46438023168⟩, 18,
    [⟨⟨6113418571, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨15474590740, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨7737295348, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨241790482, 429981696⟩, true, 16, 16⟩,
     ⟨⟨5434149844, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r11068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26113371922 46438023168 :=
  path (face J) hinv route12r11068 (by decide +kernel)

/-- Row (2,12), `t = 11123 + 19683z`: buyer `26243133202 + 46438023168z`. -/
def route12r11123 : Chain :=
  ⟨⟨26243133202, 46438023168⟩, 18,
    [⟨⟨2730576475, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨6911771707, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r11123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26243133202 46438023168 :=
  path (face J) hinv route12r11123 (by decide +kernel)

/-- Row (2,12), `t = 11129 + 19683z`: buyer `26257288978 + 46438023168z`. -/
def route12r11129 : Chain :=
  ⟨⟨26257288978, 46438023168⟩, 18,
    [⟨⟨21856394971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨16392296242, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r11129_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26257288978 46438023168 :=
  path (face J) hinv route12r11129 (by decide +kernel)

/-- Row (2,12), `t = 11182 + 19683z`: buyer `26382331666 + 46438023168z`. -/
def route12r11182 : Chain :=
  ⟨⟨26382331666, 46438023168⟩, 18,
    [⟨⟨24705539659, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨12352769812, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨10980239572, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨25763995, 45349632⟩, true, 8, 8⟩,
     ⟨⟨10980239851, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r11182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26382331666 46438023168 :=
  path (face J) hinv route12r11182 (by decide +kernel)

/-- Row (2,12), `t = 11207 + 19683z`: buyer `26441314066 + 46438023168z`. -/
def route12r11207 : Chain :=
  ⟨⟨26441314066, 46438023168⟩, 18,
    [⟨⟨6190193323, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨22009576267, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨24760773298, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r11207_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26441314066 46438023168 :=
  path (face J) hinv route12r11207 (by decide +kernel)

/-- Row (2,12), `t = 11297 + 19683z`: buyer `26653650706 + 46438023168z`. -/
def route12r11297 : Chain :=
  ⟨⟨26653650706, 46438023168⟩, 18,
    [⟨⟨2773290484, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12479807188, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4159935730, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨22186323892, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26653650706 46438023168 :=
  path (face J) hinv route12r11297 (by decide +kernel)

/-- Row (2,12), `t = 11314 + 19683z`: buyer `26693758738 + 46438023168z`. -/
def route12r11314 : Chain :=
  ⟨⟨26693758738, 46438023168⟩, 18,
    [⟨⟨5554927387, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r11314_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26693758738 46438023168 :=
  path (face J) hinv route12r11314 (by decide +kernel)

/-- Row (2,12), `t = 11409 + 19683z`: buyer `26917891858 + 46438023168z`. -/
def route12r11409 : Chain :=
  ⟨⟨26917891858, 46438023168⟩, 18,
    [⟨⟨10634228875, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨11203138315, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨350098066, 603979776⟩, false, 26, 26⟩,
     ⟨⟨131286772, 226492416⟩, false, 23, 23⟩,
     ⟨⟨5981753746, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r11409_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26917891858 46438023168 :=
  path (face J) hinv route12r11409 (by decide +kernel)

/-- Row (2,12), `t = 11419 + 19683z`: buyer `26941484818 + 46438023168z`. -/
def route12r11419 : Chain :=
  ⟨⟨26941484818, 46438023168⟩, 18,
    [⟨⟨10643549554, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨262803691, 452984832⟩, true, 24, 24⟩,
     ⟨⟨22425915115, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11419_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26941484818 46438023168 :=
  path (face J) hinv route12r11419 (by decide +kernel)

/-- Row (2,12), `t = 11510 + 19683z`: buyer `27156180754 + 46438023168z`. -/
def route12r11510 : Chain :=
  ⟨⟨27156180754, 46438023168⟩, 18,
    [⟨⟨2825578324, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3178775764, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨8476734898, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨22604626603, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11510_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27156180754 46438023168 :=
  path (face J) hinv route12r11510 (by decide +kernel)

/-- Row (2,12), `t = 11692 + 19683z`: buyer `27585572626 + 46438023168z`. -/
def route12r11692 : Chain :=
  ⟨⟨27585572626, 46438023168⟩, 18,
    [⟨⟨9687114667, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨22962049588, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22962049579, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27585572626 46438023168 :=
  path (face J) hinv route12r11692 (by decide +kernel)

/-- Row (2,12), `t = 11726 + 19683z`: buyer `27665788690 + 46438023168z`. -/
def route12r11726 : Chain :=
  ⟨⟨27665788690, 46438023168⟩, 18,
    [⟨⟨21859388596, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨8197270795, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨1536988276, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨11514410452, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r11726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27665788690 46438023168 :=
  path (face J) hinv route12r11726 (by decide +kernel)

/-- Row (2,12), `t = 11782 + 19683z`: buyer `27797909266 + 46438023168z`. -/
def route12r11782 : Chain :=
  ⟨⟨27797909266, 46438023168⟩, 18,
    [⟨⟨7321260052, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨23138797204, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27797909266 46438023168 :=
  path (face J) hinv route12r11782 (by decide +kernel)

/-- Row (2,12), `t = 11783 + 19683z`: buyer `27800268562 + 46438023168z`. -/
def route12r11783 : Chain :=
  ⟨⟨27800268562, 46438023168⟩, 18,
    [⟨⟨23140761067, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27800268562 46438023168 :=
  path (face J) hinv route12r11783 (by decide +kernel)

/-- Row (2,12), `t = 11874 + 19683z`: buyer `28014964498 + 46438023168z`. -/
def route12r11874 : Chain :=
  ⟨⟨28014964498, 46438023168⟩, 18,
    [⟨⟨23319472555, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r11874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28014964498 46438023168 :=
  path (face J) hinv route12r11874 (by decide +kernel)

/-- Row (2,12), `t = 11908 + 19683z`: buyer `28095180562 + 46438023168z`. -/
def route12r11908 : Chain :=
  ⟨⟨28095180562, 46438023168⟩, 18,
    [⟨⟨11693121931, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1387416331, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨4384920754, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1096230196, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨11693121940, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r11908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28095180562 46438023168 :=
  path (face J) hinv route12r11908 (by decide +kernel)

/-- Row (2,12), `t = 11967 + 19683z`: buyer `28234379026 + 46438023168z`. -/
def route12r11967 : Chain :=
  ⟨⟨28234379026, 46438023168⟩, 18,
    [⟨⟨784288306, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨11751055867, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1323486514, 2176782336⟩, false, 12, 12⟩,
     ⟨⟨17626583755, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨6274306450, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r11967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28234379026 46438023168 :=
  path (face J) hinv route12r11967 (by decide +kernel)

/-- Row (2,12), `t = 11995 + 19683z`: buyer `28300439314 + 46438023168z`. -/
def route12r11995 : Chain :=
  ⟨⟨28300439314, 46438023168⟩, 18,
    [⟨⟨4969075762, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨23557099915, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r11995_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28300439314 46438023168 :=
  path (face J) hinv route12r11995 (by decide +kernel)

/-- Row (2,12), `t = 12055 + 19683z`: buyer `28441997074 + 46438023168z`. -/
def route12r12055 : Chain :=
  ⟨⟨28441997074, 46438023168⟩, 18,
    [⟨⟨2809086130, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨702271531, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨17756198731, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨23674931668, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r12055_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28441997074 46438023168 :=
  path (face J) hinv route12r12055 (by decide +kernel)

/-- Row (2,12), `t = 12070 + 19683z`: buyer `28477386514 + 46438023168z`. -/
def route12r12070 : Chain :=
  ⟨⟨28477386514, 46438023168⟩, 18,
    [⟨⟨24027794866, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨23704389595, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨4444573051, 7247757312⟩, false, 28, 28⟩], 18⟩

theorem row12r12070_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28477386514 46438023168 :=
  path (face J) hinv route12r12070 (by decide +kernel)

/-- Row (2,12), `t = 12090 + 19683z`: buyer `28524572434 + 46438023168z`. -/
def route12r12090 : Chain :=
  ⟨⟨28524572434, 46438023168⟩, 18,
    [⟨⟨25355175499, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2225968660, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨11004850, 17915904⟩, true, 13, 13⟩,
     ⟨⟨11871833428, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r12090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28524572434 46438023168 :=
  path (face J) hinv route12r12090 (by decide +kernel)

/-- Row (2,12), `t = 12181 + 19683z`: buyer `28739268370 + 46438023168z`. -/
def route12r12181 : Chain :=
  ⟨⟨28739268370, 46438023168⟩, 18,
    [⟨⟨11961189163, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3364084459, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨13456337842, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨11961189172, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r12181_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28739268370 46438023168 :=
  path (face J) hinv route12r12181 (by decide +kernel)

/-- Row (2,12), `t = 12488 + 19683z`: buyer `29463572242 + 46438023168z`. -/
def route12r12488 : Chain :=
  ⟨⟨29463572242, 46438023168⟩, 18,
    [⟨⟨4598490772, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨12262642066, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r12488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29463572242 46438023168 :=
  path (face J) hinv route12r12488 (by decide +kernel)

/-- Row (2,12), `t = 12727 + 19683z`: buyer `30027443986 + 46438023168z`. -/
def route12r12727 : Chain :=
  ⟨⟨30027443986, 46438023168⟩, 18,
    [⟨⟨12497323636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨4686496363, 7247757312⟩, false, 28, 28⟩], 18⟩

theorem row12r12727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30027443986 46438023168 :=
  path (face J) hinv route12r12727 (by decide +kernel)

/-- Row (2,12), `t = 12800 + 19683z`: buyer `30199672594 + 46438023168z`. -/
def route12r12800 : Chain :=
  ⟨⟨30199672594, 46438023168⟩, 18,
    [⟨⟨392781394, 603979776⟩, true, 26, 26⟩,
     ⟨⟨139813300, 214990848⟩, false, 15, 15⟩,
     ⟨⟨7953823252, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨14140130194, 21743271936⟩, false, 28, 28⟩], 18⟩

theorem row12r12800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30199672594 46438023168 :=
  path (face J) hinv route12r12800 (by decide +kernel)

/-- Row (2,12), `t = 12850 + 19683z`: buyer `30317637394 + 46438023168z`. -/
def route12r12850 : Chain :=
  ⟨⟨30317637394, 46438023168⟩, 18,
    [⟨⟨25580506546, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨10646522866, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨12618101179, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r12850_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30317637394 46438023168 :=
  path (face J) hinv route12r12850 (by decide +kernel)

/-- Row (2,12), `t = 12941 + 19683z`: buyer `30532333330 + 46438023168z`. -/
def route12r12941 : Chain :=
  ⟨⟨30532333330, 46438023168⟩, 18,
    [⟨⟨24124312756, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨6784962994, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨7147944370, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨12707456923, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r12941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30532333330 46438023168 :=
  path (face J) hinv route12r12941 (by decide +kernel)

/-- Row (2,12), `t = 12943 + 19683z`: buyer `30537051922 + 46438023168z`. -/
def route12r12943 : Chain :=
  ⟨⟨30537051922, 46438023168⟩, 18,
    [⟨⟨16085360683, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨29821339, 45349632⟩, false, 8, 8⟩,
     ⟨⟨12709420507, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3177355195, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨12709420786, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r12943_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30537051922 46438023168 :=
  path (face J) hinv route12r12943 (by decide +kernel)

/-- Row (2,12), `t = 12956 + 19683z`: buyer `30567722770 + 46438023168z`. -/
def route12r12956 : Chain :=
  ⟨⟨30567722770, 46438023168⟩, 18,
    [⟨⟨7156229563, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1590273172, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7156229554, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨6361092946, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r12956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30567722770 46438023168 :=
  path (face J) hinv route12r12956 (by decide +kernel)

/-- Row (2,12), `t = 12987 + 19683z`: buyer `30640860946 + 46438023168z`. -/
def route12r12987 : Chain :=
  ⟨⟨30640860946, 46438023168⟩, 18,
    [⟨⟨19128938635, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨19128938644, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6376312882, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨10760027986, 16307453952⟩, false, 26, 26⟩], 18⟩

theorem row12r12987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30640860946 46438023168 :=
  path (face J) hinv route12r12987 (by decide +kernel)

/-- Row (2,12), `t = 13034 + 19683z`: buyer `30751747858 + 46438023168z`. -/
def route12r13034 : Chain :=
  ⟨⟨30751747858, 46438023168⟩, 18,
    [⟨⟨14398623595, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3599655931, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨18223258132, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨12798776530, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r13034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30751747858 46438023168 :=
  path (face J) hinv route12r13034 (by decide +kernel)

/-- Row (2,12), `t = 13214 + 19683z`: buyer `31176421138 + 46438023168z`. -/
def route12r13214 : Chain :=
  ⟨⟨31176421138, 46438023168⟩, 18,
    [⟨⟨12975524146, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨12316610836, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨14597464690, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨3649366162, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨12975524155, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r13214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31176421138 46438023168 :=
  path (face J) hinv route12r13214 (by decide +kernel)

/-- Row (2,12), `t = 13216 + 19683z`: buyer `31181139730 + 46438023168z`. -/
def route12r13216 : Chain :=
  ⟨⟨31181139730, 46438023168⟩, 18,
    [⟨⟨26309086642, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨9238856212, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨12977488018, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7299837010, 10871635968⟩, false, 27, 27⟩], 18⟩

theorem row12r13216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31181139730 46438023168 :=
  path (face J) hinv route12r13216 (by decide +kernel)

/-- Row (2,12), `t = 13375 + 19683z`: buyer `31556267794 + 46438023168z`. -/
def route12r13375 : Chain :=
  ⟨⟨31556267794, 46438023168⟩, 18,
    [⟨⟨29550633931, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨6233336875, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨1846914571, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨26267230171, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r13375_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31556267794 46438023168 :=
  path (face J) hinv route12r13375 (by decide +kernel)

/-- Row (2,12), `t = 13398 + 19683z`: buyer `31610531602 + 46438023168z`. -/
def route12r13398 : Chain :=
  ⟨⟨31610531602, 46438023168⟩, 18,
    [⟨⟨878070322, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨24976222642, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨28098250516, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨16650817300, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1644524875, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨7024562578, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r13398_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31610531602 46438023168 :=
  path (face J) hinv route12r13398 (by decide +kernel)

/-- Row (2,12), `t = 13528 + 19683z`: buyer `31917240082 + 46438023168z`. -/
def route12r13528 : Chain :=
  ⟨⟨31917240082, 46438023168⟩, 18,
    [⟨⟨9962887924, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3320962642, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r13528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31917240082 46438023168 :=
  path (face J) hinv route12r13528 (by decide +kernel)

/-- Row (2,12), `t = 13596 + 19683z`: buyer `32077672210 + 46438023168z`. -/
def route12r13596 : Chain :=
  ⟨⟨32077672210, 46438023168⟩, 18,
    [⟨⟨891046450, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨4752247771, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨26701244020, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨6675310900, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7128371602, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r13596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32077672210 46438023168 :=
  path (face J) hinv route12r13596 (by decide +kernel)

/-- Row (2,12), `t = 13663 + 19683z`: buyer `32235745042 + 46438023168z`. -/
def route12r13663 : Chain :=
  ⟨⟨32235745042, 46438023168⟩, 18,
    [⟨⟨27198909874, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨7546731346, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨26832822571, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r13663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32235745042 46438023168 :=
  path (face J) hinv route12r13663 (by decide +kernel)

/-- Row (2,12), `t = 13739 + 19683z`: buyer `32415051538 + 46438023168z`. -/
def route12r13739 : Chain :=
  ⟨⟨32415051538, 46438023168⟩, 18,
    [⟨⟨3201486571, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨26982076123, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r13739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32415051538 46438023168 :=
  path (face J) hinv route12r13739 (by decide +kernel)

/-- Row (2,12), `t = 13921 + 19683z`: buyer `32844443410 + 46438023168z`. -/
def route12r13921 : Chain :=
  ⟨⟨32844443410, 46438023168⟩, 18,
    [⟨⟨19463373874, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨27339499099, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r13921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32844443410 46438023168 :=
  path (face J) hinv route12r13921 (by decide +kernel)

/-- Row (2,12), `t = 14154 + 19683z`: buyer `33394159378 + 46438023168z`. -/
def route12r14154 : Chain :=
  ⟨⟨33394159378, 46438023168⟩, 18,
    [⟨⟨927615538, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨13898539531, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7420924306, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r14154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33394159378 46438023168 :=
  path (face J) hinv route12r14154 (by decide +kernel)

/-- Row (2,12), `t = 14178 + 19683z`: buyer `33450782482 + 46438023168z`. -/
def route12r14178 : Chain :=
  ⟨⟨33450782482, 46438023168⟩, 18,
    [⟨⟨29734028875, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨326299348, 452984832⟩, true, 24, 24⟩,
     ⟨⟨27844211764, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r14178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33450782482 46438023168 :=
  path (face J) hinv route12r14178 (by decide +kernel)

/-- Row (2,12), `t = 14194 + 19683z`: buyer `33488531218 + 46438023168z`. -/
def route12r14194 : Chain :=
  ⟨⟨33488531218, 46438023168⟩, 18,
    [⟨⟨27875633563, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r14194_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33488531218 46438023168 :=
  path (face J) hinv route12r14194 (by decide +kernel)

/-- Row (2,12), `t = 14282 + 19683z`: buyer `33696149266 + 46438023168z`. -/
def route12r14282 : Chain :=
  ⟨⟨33696149266, 46438023168⟩, 18,
    [⟨⟨28431125938, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨7012113364, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨9750043, 13436928⟩, false, 11, 11⟩,
     ⟨⟨8874705979, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r14282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33696149266 46438023168 :=
  path (face J) hinv route12r14282 (by decide +kernel)

/-- Row (2,12), `t = 14360 + 19683z`: buyer `33880174354 + 46438023168z`. -/
def route12r14360 : Chain :=
  ⟨⟨33880174354, 46438023168⟩, 18,
    [⟨⟨2230793371, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨3525204340, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1321951627, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨28201634740, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r14360_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33880174354 46438023168 :=
  path (face J) hinv route12r14360 (by decide +kernel)

/-- Row (2,12), `t = 14376 + 19683z`: buyer `33917923090 + 46438023168z`. -/
def route12r14376 : Chain :=
  ⟨⟨33917923090, 46438023168⟩, 18,
    [⟨⟨30149264971, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨28233056539, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r14376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33917923090 46438023168 :=
  path (face J) hinv route12r14376 (by decide +kernel)

/-- Row (2,12), `t = 14377 + 19683z`: buyer `33920282386 + 46438023168z`. -/
def route12r14377 : Chain :=
  ⟨⟨33920282386, 46438023168⟩, 18,
    [⟨⟨28620238258, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨10050454036, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨28235020402, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r14377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33920282386 46438023168 :=
  path (face J) hinv route12r14377 (by decide +kernel)

/-- Row (2,12), `t = 14468 + 19683z`: buyer `34134978322 + 46438023168z`. -/
def route12r14468 : Chain :=
  ⟨⟨34134978322, 46438023168⟩, 18,
    [⟨⟨749190196, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨14206866004, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨28413731890, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r14468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34134978322 46438023168 :=
  path (face J) hinv route12r14468 (by decide +kernel)

/-- Row (2,12), `t = 14542 + 19683z`: buyer `34309566226 + 46438023168z`. -/
def route12r14542 : Chain :=
  ⟨⟨34309566226, 46438023168⟩, 18,
    [⟨⟨20331594802, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨13236715, 17915904⟩, true, 13, 13⟩,
     ⟨⟨28559057716, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r14542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34309566226 46438023168 :=
  path (face J) hinv route12r14542 (by decide +kernel)

/-- Row (2,12), `t = 14558 + 19683z`: buyer `34347314962 + 46438023168z`. -/
def route12r14558 : Chain :=
  ⟨⟨34347314962, 46438023168⟩, 18,
    [⟨⟨18092412820, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨6784654834, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨14295239668, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨28590479515, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r14558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34347314962 46438023168 :=
  path (face J) hinv route12r14558 (by decide +kernel)

/-- Row (2,12), `t = 14594 + 19683z`: buyer `34432249618 + 46438023168z`. -/
def route12r14594 : Chain :=
  ⟨⟨34432249618, 46438023168⟩, 18,
    [⟨⟨12091434706, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨7165294642, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨21495883924, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r14594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34432249618 46438023168 :=
  path (face J) hinv route12r14594 (by decide +kernel)

/-- Row (2,12), `t = 14635 + 19683z`: buyer `34528980754 + 46438023168z`. -/
def route12r14635 : Chain :=
  ⟨⟨34528980754, 46438023168⟩, 18,
    [⟨⟨16167204523, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨284189131, 382205952⟩, false, 19, 19⟩,
     ⟨⟨8083602379, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3592712116, 4831838208⟩, false, 29, 29⟩], 18⟩

theorem row12r14635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34528980754 46438023168 :=
  path (face J) hinv route12r14635 (by decide +kernel)

/-- Row (2,12), `t = 14683 + 19683z`: buyer `34642226962 + 46438023168z`. -/
def route12r14683 : Chain :=
  ⟨⟨34642226962, 46438023168⟩, 18,
    [⟨⟨7208990578, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨32440457620, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r14683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34642226962 46438023168 :=
  path (face J) hinv route12r14683 (by decide +kernel)

/-- Row (2,12), `t = 14729 + 19683z`: buyer `34750754578 + 46438023168z`. -/
def route12r14729 : Chain :=
  ⟨⟨34750754578, 46438023168⟩, 18,
    [⟨⟨14463150004, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2711840626, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨677960155, 905969664⟩, true, 25, 25⟩,
     ⟨⟨8135521876, 10871635968⟩, false, 27, 27⟩], 18⟩

theorem row12r14729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34750754578 46438023168 :=
  path (face J) hinv route12r14729 (by decide +kernel)

/-- Row (2,12), `t = 14830 + 19683z`: buyer `34989043474 + 46438023168z`. -/
def route12r14830 : Chain :=
  ⟨⟨34989043474, 46438023168⟩, 18,
    [⟨⟨29124650098, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨31101371956, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨107990875, 143327232⟩, true, 16, 16⟩,
     ⟨⟨6143480884, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r14830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34989043474 46438023168 :=
  path (face J) hinv route12r14830 (by decide +kernel)

/-- Row (2,12), `t = 14922 + 19683z`: buyer `35206098706 + 46438023168z`. -/
def route12r14922 : Chain :=
  ⟨⟨35206098706, 46438023168⟩, 18,
    [⟨⟨29305325467, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r14922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35206098706 46438023168 :=
  path (face J) hinv route12r14922 (by decide +kernel)

/-- Row (2,12), `t = 15270 + 19683z`: buyer `36027133714 + 46438023168z`. -/
def route12r15270 : Chain :=
  ⟨⟨36027133714, 46438023168⟩, 18,
    [⟨⟨29988749620, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14994374932, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6325751755, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨35182747, 45349632⟩, true, 8, 8⟩,
     ⟨⟨8006029714, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r15270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36027133714 46438023168 :=
  path (face J) hinv route12r15270 (by decide +kernel)

/-- Row (2,12), `t = 15301 + 19683z`: buyer `36100271890 + 46438023168z`. -/
def route12r15301 : Chain :=
  ⟨⟨36100271890, 46438023168⟩, 18,
    [⟨⟨9507890539, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1878101803, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨30049629355, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r15301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36100271890 46438023168 :=
  path (face J) hinv route12r15301 (by decide +kernel)

/-- Row (2,12), `t = 15337 + 19683z`: buyer `36185206546 + 46438023168z`. -/
def route12r15337 : Chain :=
  ⟨⟨36185206546, 46438023168⟩, 18,
    [⟨⟨12707013547, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨15060164203, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r15337_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36185206546 46438023168 :=
  path (face J) hinv route12r15337 (by decide +kernel)

/-- Row (2,12), `t = 15523 + 19683z`: buyer `36624035602 + 46438023168z`. -/
def route12r15523 : Chain :=
  ⟨⟨36624035602, 46438023168⟩, 18,
    [⟨⟨30901530034, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨17148153835, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨30485606932, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨339111442, 429981696⟩, false, 16, 16⟩,
     ⟨⟨5716051147, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨6430557691, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r15523_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36624035602 46438023168 :=
  path (face J) hinv route12r15523 (by decide +kernel)

/-- Row (2,12), `t = 15574 + 19683z`: buyer `36744359698 + 46438023168z`. -/
def route12r15574 : Chain :=
  ⟨⟨36744359698, 46438023168⟩, 18,
    [⟨⟨30585763819, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r15574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36744359698 46438023168 :=
  path (face J) hinv route12r15574 (by decide +kernel)

/-- Row (2,12), `t = 15594 + 19683z`: buyer `36791545618 + 46438023168z`. -/
def route12r15594 : Chain :=
  ⟨⟨36791545618, 46438023168⟩, 18,
    [⟨⟨1021987378, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨15312520594, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2422488619, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨12919939291, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨8175899026, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r15594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36791545618 46438023168 :=
  path (face J) hinv route12r15594 (by decide +kernel)

/-- Row (2,12), `t = 15665 + 19683z`: buyer `36959055634 + 46438023168z`. -/
def route12r15665 : Chain :=
  ⟨⟨36959055634, 46438023168⟩, 18,
    [⟨⟨1442084779, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨912569275, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨30764475307, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r15665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36959055634 46438023168 :=
  path (face J) hinv route12r15665 (by decide +kernel)

/-- Row (2,12), `t = 15769 + 19683z`: buyer `37204422418 + 46438023168z`. -/
def route12r15769 : Chain :=
  ⟨⟨37204422418, 46438023168⟩, 18,
    [⟨⟨31391231410, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨4354975828, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨38276155, 47775744⟩, false, 16, 16⟩,
     ⟨⟨7742179252, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r15769_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37204422418 46438023168 :=
  path (face J) hinv route12r15769 (by decide +kernel)

/-- Row (2,12), `t = 15937 + 19683z`: buyer `37600784146 + 46438023168z`. -/
def route12r15937 : Chain :=
  ⟨⟨37600784146, 46438023168⟩, 18,
    [⟨⟨13204116235, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨23473984402, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨1956165364, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨31298645908, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r15937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37600784146 46438023168 :=
  path (face J) hinv route12r15937 (by decide +kernel)

/-- Row (2,12), `t = 16028 + 19683z`: buyer `37815480082 + 46438023168z`. -/
def route12r16028 : Chain :=
  ⟨⟨37815480082, 46438023168⟩, 18,
    [⟨⟨31906811314, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨31477357387, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1867431115, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨6639755122, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨31477357396, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r16028_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37815480082 46438023168 :=
  path (face J) hinv route12r16028 (by decide +kernel)

/-- Row (2,12), `t = 16068 + 19683z`: buyer `37909851922 + 46438023168z`. -/
def route12r16068 : Chain :=
  ⟨⟨37909851922, 46438023168⟩, 18,
    [⟨⟨33697646155, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨7888978027, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2106102898, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨17750200555, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨35500400884, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r16068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37909851922 46438023168 :=
  path (face J) hinv route12r16068 (by decide +kernel)

/-- Row (2,12), `t = 16201 + 19683z`: buyer `38223638290 + 46438023168z`. -/
def route12r16201 : Chain :=
  ⟨⟨38223638290, 46438023168⟩, 18,
    [⟨⟨23862829204, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7954276402, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r16201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38223638290 46438023168 :=
  path (face J) hinv route12r16201 (by decide +kernel)

/-- Row (2,12), `t = 16210 + 19683z`: buyer `38244871954 + 46438023168z`. -/
def route12r16210 : Chain :=
  ⟨⟨38244871954, 46438023168⟩, 18,
    [⟨⟨32269110706, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨10072723474, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨944317819, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨5969021275, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨31834780372, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r16210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38244871954 46438023168 :=
  path (face J) hinv route12r16210 (by decide +kernel)

/-- Row (2,12), `t = 16226 + 19683z`: buyer `38282620690 + 46438023168z`. -/
def route12r16226 : Chain :=
  ⟨⟨38282620690, 46438023168⟩, 18,
    [⟨⟨7966550539, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨8507249074, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨472624939, 573308928⟩, true, 18, 18⟩,
     ⟨⟨10082665531, 12230590464⟩, false, 24, 24⟩], 18⟩

theorem row12r16226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38282620690 46438023168 :=
  path (face J) hinv route12r16226 (by decide +kernel)

/-- Row (2,12), `t = 16279 + 19683z`: buyer `38407663378 + 46438023168z`. -/
def route12r16279 : Chain :=
  ⟨⟨38407663378, 46438023168⟩, 18,
    [⟨⟨15173397874, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨8991643186, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨15985143442, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r16279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38407663378 46438023168 :=
  path (face J) hinv route12r16279 (by decide +kernel)

/-- Row (2,12), `t = 16336 + 19683z`: buyer `38542143250 + 46438023168z`. -/
def route12r16336 : Chain :=
  ⟨⟨38542143250, 46438023168⟩, 18,
    [⟨⟨9023126356, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨16041113524, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r16336_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38542143250 46438023168 :=
  path (face J) hinv route12r16336 (by decide +kernel)

/-- Row (2,12), `t = 16370 + 19683z`: buyer `38622359314 + 46438023168z`. -/
def route12r16370 : Chain :=
  ⟨⟨38622359314, 46438023168⟩, 18,
    [⟨⟨4018624795, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨13562858386, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1695357298, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨8582746546, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨16074499186, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r16370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38622359314 46438023168 :=
  path (face J) hinv route12r16370 (by decide +kernel)

/-- Row (2,12), `t = 16392 + 19683z`: buyer `38674263826 + 46438023168z`. -/
def route12r16392 : Chain :=
  ⟨⟨38674263826, 46438023168⟩, 18,
    [⟨⟨34377123403, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨37767835, 45349632⟩, false, 8, 8⟩,
     ⟨⟨9054056980, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨32192203348, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r16392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 38674263826 46438023168 :=
  path (face J) hinv route12r16392 (by decide +kernel)

/-- Row (2,12), `t = 16669 + 19683z`: buyer `39327788818 + 46438023168z`. -/
def route12r16669 : Chain :=
  ⟨⟨39327788818, 46438023168⟩, 18,
    [⟨⟨18665337268, 22039921152⟩, false, 9, 9⟩,
     ⟨⟨16368096628, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨36828217675, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨27621163243, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨24552144946, 28991029248⟩, false, 30, 30⟩], 18⟩

theorem row12r16669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39327788818 46438023168 :=
  path (face J) hinv route12r16669 (by decide +kernel)

/-- Row (2,12), `t = 16696 + 19683z`: buyer `39391489810 + 46438023168z`. -/
def route12r16696 : Chain :=
  ⟨⟨39391489810, 46438023168⟩, 18,
    [⟨⟨33236569522, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨10374713362, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨12295956331, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨648419572, 764411904⟩, true, 20, 20⟩,
     ⟨⟨32789217547, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r16696_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39391489810 46438023168 :=
  path (face J) hinv route12r16696 (by decide +kernel)

/-- Row (2,12), `t = 16732 + 19683z`: buyer `39476424466 + 46438023168z`. -/
def route12r16732 : Chain :=
  ⟨⟨39476424466, 46438023168⟩, 18,
    [⟨⟨16429958299, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r16732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39476424466 46438023168 :=
  path (face J) hinv route12r16732 (by decide +kernel)

/-- Row (2,12), `t = 16734 + 19683z`: buyer `39481143058 + 46438023168z`. -/
def route12r16734 : Chain :=
  ⟨⟨39481143058, 46438023168⟩, 18,
    [⟨⟨35094349387, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨8215960852, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1026995131, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨16431922162, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r16734_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39481143058 46438023168 :=
  path (face J) hinv route12r16734 (by decide +kernel)

/-- Row (2,12), `t = 16747 + 19683z`: buyer `39511813906 + 46438023168z`. -/
def route12r16747 : Chain :=
  ⟨⟨39511813906, 46438023168⟩, 18,
    [⟨⟨24667030900, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9250136596, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨8222343634, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r16747_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39511813906 46438023168 :=
  path (face J) hinv route12r16747 (by decide +kernel)

/-- Row (2,12), `t = 16799 + 19683z`: buyer `39634497298 + 46438023168z`. -/
def route12r16799 : Chain :=
  ⟨⟨39634497298, 46438023168⟩, 18,
    [⟨⟨8247873844, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨32991495499, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12371810770, 14495514624⟩, false, 29, 29⟩], 18⟩

theorem row12r16799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39634497298 46438023168 :=
  path (face J) hinv route12r16799 (by decide +kernel)

/-- Row (2,12), `t = 16916 + 19683z`: buyer `39910534930 + 46438023168z`. -/
def route12r16916 : Chain :=
  ⟨⟨39910534930, 46438023168⟩, 18,
    [⟨⟨33674513842, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨4152658411, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨389311723, 452984832⟩, false, 24, 24⟩,
     ⟨⟨9343481428, 10871635968⟩, false, 27, 27⟩], 18⟩

theorem row12r16916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39910534930 46438023168 :=
  path (face J) hinv route12r16916 (by decide +kernel)

/-- Row (2,12), `t = 17060 + 19683z`: buyer `40250273554 + 46438023168z`. -/
def route12r17060 : Chain :=
  ⟨⟨40250273554, 46438023168⟩, 18,
    [⟨⟨3975335659, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨15901342642, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨33504063499, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r17060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40250273554 46438023168 :=
  path (face J) hinv route12r17060 (by decide +kernel)

/-- Row (2,12), `t = 17096 + 19683z`: buyer `40335208210 + 46438023168z`. -/
def route12r17096 : Chain :=
  ⟨⟨40335208210, 46438023168⟩, 18,
    [⟨⟨16787381275, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r17096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40335208210 46438023168 :=
  path (face J) hinv route12r17096 (by decide +kernel)

/-- Row (2,12), `t = 17120 + 19683z`: buyer `40391831314 + 46438023168z`. -/
def route12r17120 : Chain :=
  ⟨⟨40391831314, 46438023168⟩, 18,
    [⟨⟨37824632155, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨7092118450, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨33621895252, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r17120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40391831314 46438023168 :=
  path (face J) hinv route12r17120 (by decide +kernel)

/-- Row (2,12), `t = 17241 + 19683z`: buyer `40677306130 + 46438023168z`. -/
def route12r17241 : Chain :=
  ⟨⟨40677306130, 46438023168⟩, 18,
    [⟨⟨33859522612, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1058110075, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨9039401362, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r17241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40677306130 46438023168 :=
  path (face J) hinv route12r17241 (by decide +kernel)

/-- Row (2,12), `t = 17333 + 19683z`: buyer `40894361362 + 46438023168z`. -/
def route12r17333 : Chain :=
  ⟨⟨40894361362, 46438023168⟩, 18,
    [⟨⟨21541062772, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨34040197963, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r17333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40894361362 46438023168 :=
  path (face J) hinv route12r17333 (by decide +kernel)

/-- Row (2,12), `t = 17453 + 19683z`: buyer `41177476882 + 46438023168z`. -/
def route12r17453 : Chain :=
  ⟨⟨41177476882, 46438023168⟩, 18,
    [⟨⟨34275861451, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨35744338, 40310784⟩, false, 11, 11⟩,
     ⟨⟨1355637106, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨38560344148, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r17453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41177476882 46438023168 :=
  path (face J) hinv route12r17453 (by decide +kernel)

/-- Row (2,12), `t = 17457 + 19683z`: buyer `41186914066 + 46438023168z`. -/
def route12r17457 : Chain :=
  ⟨⟨41186914066, 46438023168⟩, 18,
    [⟨⟨17141858452, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14463443188, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨5423791195, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨4067843419, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨482659156, 544195584⟩, true, 10, 10⟩,
     ⟨⟨535682836, 603979776⟩, true, 26, 26⟩,
     ⟨⟨12856393972, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨9152647570, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r17457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41186914066 46438023168 :=
  path (face J) hinv route12r17457 (by decide +kernel)

/-- Row (2,12), `t = 17515 + 19683z`: buyer `41323753234 + 46438023168z`. -/
def route12r17515 : Chain :=
  ⟨⟨41323753234, 46438023168⟩, 18,
    [⟨⟨25798215700, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6449553883, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨34397620939, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r17515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41323753234 46438023168 :=
  path (face J) hinv route12r17515 (by decide +kernel)

/-- Row (2,12), `t = 17530 + 19683z`: buyer `41359142674 + 46438023168z`. -/
def route12r17530 : Chain :=
  ⟨⟨41359142674, 46438023168⟩, 18,
    [⟨⟨14523923899, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨5446471474, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨1361617867, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨34427078875, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r17530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41359142674 46438023168 :=
  path (face J) hinv route12r17530 (by decide +kernel)

/-- Row (2,12), `t = 17697 + 19683z`: buyer `41753145106 + 46438023168z`. -/
def route12r17697 : Chain :=
  ⟨⟨41753145106, 46438023168⟩, 18,
    [⟨⟨4887428050, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨34755043915, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r17697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41753145106 46438023168 :=
  path (face J) hinv route12r17697 (by decide +kernel)

/-- Row (2,12), `t = 17713 + 19683z`: buyer `41790893842 + 46438023168z`. -/
def route12r17713 : Chain :=
  ⟨⟨41790893842, 46438023168⟩, 18,
    [⟨⟨8696616427, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r17713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41790893842 46438023168 :=
  path (face J) hinv route12r17713 (by decide +kernel)

/-- Row (2,12), `t = 17970 + 19683z`: buyer `42397232914 + 46438023168z`. -/
def route12r17970 : Chain :=
  ⟨⟨42397232914, 46438023168⟩, 18,
    [⟨⟨1177700914, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨5583174706, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨35291178388, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1102849291, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨9421607314, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r17970_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42397232914 46438023168 :=
  path (face J) hinv route12r17970 (by decide +kernel)

/-- Row (2,12), `t = 18076 + 19683z`: buyer `42647318290 + 46438023168z`. -/
def route12r18076 : Chain :=
  ⟨⟨42647318290, 46438023168⟩, 18,
    [⟨⟨35499347803, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r18076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42647318290 46438023168 :=
  path (face J) hinv route12r18076 (by decide +kernel)

/-- Row (2,12), `t = 18077 + 19683z`: buyer `42649677586 + 46438023168z`. -/
def route12r18077 : Chain :=
  ⟨⟨42649677586, 46438023168⟩, 18,
    [⟨⟨8875327915, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨14977115956, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨9984743956, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨35501311666, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42649677586 46438023168 :=
  path (face J) hinv route12r18077 (by decide +kernel)

/-- Row (2,12), `t = 18127 + 19683z`: buyer `42767642386 + 46438023168z`. -/
def route12r18127 : Chain :=
  ⟨⟨42767642386, 46438023168⟩, 18,
    [⟨⟨13349814292, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨26699628763, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨30037082347, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨17799752395, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r18127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42767642386 46438023168 :=
  path (face J) hinv route12r18127 (by decide +kernel)

/-- Row (2,12), `t = 18151 + 19683z`: buyer `42824265490 + 46438023168z`. -/
def route12r18151 : Chain :=
  ⟨⟨42824265490, 46438023168⟩, 18,
    [⟨⟨6683744530, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨35646637492, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42824265490 46438023168 :=
  path (face J) hinv route12r18151 (by decide +kernel)

/-- Row (2,12), `t = 18167 + 19683z`: buyer `42862014226 + 46438023168z`. -/
def route12r18167 : Chain :=
  ⟨⟨42862014226, 46438023168⟩, 18,
    [⟨⟨35678059291, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r18167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42862014226 46438023168 :=
  path (face J) hinv route12r18167 (by decide +kernel)

/-- Row (2,12), `t = 18242 + 19683z`: buyer `43038961426 + 46438023168z`. -/
def route12r18242 : Chain :=
  ⟨⟨43038961426, 46438023168⟩, 18,
    [⟨⟨1889227387, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨13434505876, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨35825348980, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43038961426 46438023168 :=
  path (face J) hinv route12r18242 (by decide +kernel)

/-- Row (2,12), `t = 18255 + 19683z`: buyer `43069632274 + 46438023168z`. -/
def route12r18255 : Chain :=
  ⟨⟨43069632274, 46438023168⟩, 18,
    [⟨⟨36340002226, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨8962719796, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨132930964, 143327232⟩, false, 16, 16⟩,
     ⟨⟨40332239092, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r18255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43069632274 46438023168 :=
  path (face J) hinv route12r18255 (by decide +kernel)

/-- Row (2,12), `t = 18350 + 19683z`: buyer `43293765394 + 46438023168z`. -/
def route12r18350 : Chain :=
  ⟨⟨43293765394, 46438023168⟩, 18,
    [⟨⟨9009361531, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨36037446130, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18350_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43293765394 46438023168 :=
  path (face J) hinv route12r18350 (by decide +kernel)

/-- Row (2,12), `t = 18424 + 19683z`: buyer `43468353298 + 46438023168z`. -/
def route12r18424 : Chain :=
  ⟨⟨43468353298, 46438023168⟩, 18,
    [⟨⟨36676423090, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨36182771947, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨159006322, 169869312⟩, true, 21, 21⟩,
     ⟨⟨36182771956, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43468353298 46438023168 :=
  path (face J) hinv route12r18424 (by decide +kernel)

/-- Row (2,12), `t = 18491 + 19683z`: buyer `43626426130 + 46438023168z`. -/
def route12r18491 : Chain :=
  ⟨⟨43626426130, 46438023168⟩, 18,
    [⟨⟨36809797042, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨2553352786, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨18157175371, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r18491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43626426130 46438023168 :=
  path (face J) hinv route12r18491 (by decide +kernel)

/-- Row (2,12), `t = 18515 + 19683z`: buyer `43683049234 + 46438023168z`. -/
def route12r18515 : Chain :=
  ⟨⟨43683049234, 46438023168⟩, 18,
    [⟨⟨4545185428, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨36361483444, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43683049234 46438023168 :=
  path (face J) hinv route12r18515 (by decide +kernel)

/-- Row (2,12), `t = 18528 + 19683z`: buyer `43713720082 + 46438023168z`. -/
def route12r18528 : Chain :=
  ⟨⟨43713720082, 46438023168⟩, 18,
    [⟨⟨1214270002, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨36387013771, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨18193506859, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨21856860082, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨9714160018, 10319560704⟩, false, 19, 19⟩], 18⟩

theorem row12r18528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43713720082 46438023168 :=
  path (face J) hinv route12r18528 (by decide +kernel)

/-- Row (2,12), `t = 18532 + 19683z`: buyer `43723157266 + 46438023168z`. -/
def route12r18532 : Chain :=
  ⟨⟨43723157266, 46438023168⟩, 18,
    [⟨⟨23031128107, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨9098717275, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r18532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43723157266 46438023168 :=
  path (face J) hinv route12r18532 (by decide +kernel)

/-- Row (2,12), `t = 18622 + 19683z`: buyer `43935493906 + 46438023168z`. -/
def route12r18622 : Chain :=
  ⟨⟨43935493906, 46438023168⟩, 18,
    [⟨⟨23142976210, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨1142862994, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨36571616731, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43935493906 46438023168 :=
  path (face J) hinv route12r18622 (by decide +kernel)

/-- Row (2,12), `t = 18637 + 19683z`: buyer `43970883346 + 46438023168z`. -/
def route12r18637 : Chain :=
  ⟨⟨43970883346, 46438023168⟩, 18,
    [⟨⟨36601074667, 38654705664⟩, true, 32, 32⟩], 18⟩

theorem row12r18637_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 43970883346 46438023168 :=
  path (face J) hinv route12r18637 (by decide +kernel)

/-- Row (2,12), `t = 18713 + 19683z`: buyer `44150189842 + 46438023168z`. -/
def route12r18713 : Chain :=
  ⟨⟨44150189842, 46438023168⟩, 18,
    [⟨⟨36750328219, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44150189842 46438023168 :=
  path (face J) hinv route12r18713 (by decide +kernel)

/-- Row (2,12), `t = 18764 + 19683z`: buyer `44270513938 + 46438023168z`. -/
def route12r18764 : Chain :=
  ⟨⟨44270513938, 46438023168⟩, 18,
    [⟨⟨41456795851, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨18425242603, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r18764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44270513938 46438023168 :=
  path (face J) hinv route12r18764 (by decide +kernel)

/-- Row (2,12), `t = 18804 + 19683z`: buyer `44364885778 + 46438023168z`. -/
def route12r18804 : Chain :=
  ⟨⟨44364885778, 46438023168⟩, 18,
    [⟨⟨36929039707, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44364885778 46438023168 :=
  path (face J) hinv route12r18804 (by decide +kernel)

/-- Row (2,12), `t = 18895 + 19683z`: buyer `44579581714 + 46438023168z`. -/
def route12r18895 : Chain :=
  ⟨⟨44579581714, 46438023168⟩, 18,
    [⟨⟨37107751195, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r18895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44579581714 46438023168 :=
  path (face J) hinv route12r18895 (by decide +kernel)

/-- Row (2,12), `t = 18896 + 19683z`: buyer `44581941010 + 46438023168z`. -/
def route12r18896 : Chain :=
  ⟨⟨44581941010, 46438023168⟩, 18,
    [⟨⟨9277428763, 9663676416⟩, true, 30, 30⟩], 18⟩

theorem row12r18896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44581941010 46438023168 :=
  path (face J) hinv route12r18896 (by decide +kernel)

/-- Row (2,12), `t = 18946 + 19683z`: buyer `44699905810 + 46438023168z`. -/
def route12r18946 : Chain :=
  ⟨⟨44699905810, 46438023168⟩, 18,
    [⟨⟨11772814699, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨18603954091, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r18946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44699905810 46438023168 :=
  path (face J) hinv route12r18946 (by decide +kernel)

/-- Row (2,12), `t = 18983 + 19683z`: buyer `44787199762 + 46438023168z`. -/
def route12r18983 : Chain :=
  ⟨⟨44787199762, 46438023168⟩, 18,
    [⟨⟨37280571058, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨41940642484, 43486543872⟩, false, 29, 29⟩], 18⟩

theorem row12r18983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 44787199762 46438023168 :=
  path (face J) hinv route12r18983 (by decide +kernel)

/-- Row (2,12), `t = 19126 + 19683z`: buyer `45124579090 + 46438023168z`. -/
def route12r19126 : Chain :=
  ⟨⟨45124579090, 46438023168⟩, 18,
    [⟨⟨38073863602, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨11884662802, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨10564144651, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨18780701716, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r19126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45124579090 46438023168 :=
  path (face J) hinv route12r19126 (by decide +kernel)

/-- Row (2,12), `t = 19168 + 19683z`: buyer `45223669522 + 46438023168z`. -/
def route12r19168 : Chain :=
  ⟨⟨45223669522, 46438023168⟩, 18,
    [⟨⟨37643885659, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨9410971348, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨18821942731, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨7940507131, 8153726976⟩, false, 25, 25⟩], 18⟩

theorem row12r19168_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45223669522 46438023168 :=
  path (face J) hinv route12r19168 (by decide +kernel)

/-- Row (2,12), `t = 19196 + 19683z`: buyer `45289729810 + 46438023168z`. -/
def route12r19196 : Chain :=
  ⟨⟨45289729810, 46438023168⟩, 18,
    [⟨⟨8946119467, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨5964079627, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨19106604820, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨18849436939, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨9424718452, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r19196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45289729810 46438023168 :=
  path (face J) hinv route12r19196 (by decide +kernel)

/-- Row (2,12), `t = 19274 + 19683z`: buyer `45473754898 + 46438023168z`. -/
def route12r19274 : Chain :=
  ⟨⟨45473754898, 46438023168⟩, 18,
    [⟨⟨15968835730, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨1996104466, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨37852055083, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r19274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45473754898 46438023168 :=
  path (face J) hinv route12r19274 (by decide +kernel)

/-- Row (2,12), `t = 19378 + 19683z`: buyer `45719121682 + 46438023168z`. -/
def route12r19378 : Chain :=
  ⟨⟨45719121682, 46438023168⟩, 18,
    [⟨⟨38575508914, 39182082048⟩, false, 13, 13⟩,
     ⟨⟨42813333874, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨222986107, 226492416⟩, false, 23, 23⟩,
     ⟨⟨1189259227, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨9514074196, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r19378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45719121682 46438023168 :=
  path (face J) hinv route12r19378 (by decide +kernel)

/-- Row (2,12), `t = 19456 + 19683z`: buyer `45903146770 + 46438023168z`. -/
def route12r19456 : Chain :=
  ⟨⟨45903146770, 46438023168⟩, 18,
    [⟨⟨38209478059, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r19456_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45903146770 46438023168 :=
  path (face J) hinv route12r19456 (by decide +kernel)

/-- Row (2,12), `t = 19490 + 19683z`: buyer `45983362834 + 46438023168z`. -/
def route12r19490 : Chain :=
  ⟨⟨45983362834, 46438023168⟩, 18,
    [⟨⟨4541566699, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨3027711115, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨19138124692, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r19490_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 45983362834 46438023168 :=
  path (face J) hinv route12r19490 (by decide +kernel)

/-- Row (2,12), `t = 19546 + 19683z`: buyer `46115483410 + 46438023168z`. -/
def route12r19546 : Chain :=
  ⟨⟨46115483410, 46438023168⟩, 18,
    [⟨⟨9109231291, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨2024273620, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨38386225684, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r19546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46115483410 46438023168 :=
  path (face J) hinv route12r19546 (by decide +kernel)

/-- Row (2,12), `t = 19547 + 19683z`: buyer `46117842706 + 46438023168z`. -/
def route12r19547 : Chain :=
  ⟨⟨46117842706, 46438023168⟩, 18,
    [⟨⟨24292526194, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨38388189547, 38654705664⟩, false, 32, 32⟩], 18⟩

theorem row12r19547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46117842706 46438023168 :=
  path (face J) hinv route12r19547 (by decide +kernel)

/-- Row (2,12), `t = 19560 + 19683z`: buyer `46148513554 + 46438023168z`. -/
def route12r19560 : Chain :=
  ⟨⟨46148513554, 46438023168⟩, 18,
    [⟨⟨41020900939, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨19206859474, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨900321499, 905969664⟩, false, 25, 25⟩,
     ⟨⟨9603429940, 9663676416⟩, false, 30, 30⟩], 18⟩

theorem row12r19560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46148513554 46438023168 :=
  path (face J) hinv route12r19560 (by decide +kernel)

/-- Row (2,12), `t = 19672 + 19683z`: buyer `46412754706 + 46438023168z`. -/
def route12r19672 : Chain :=
  ⟨⟨46412754706, 46438023168⟩, 18,
    [⟨⟨27503854642, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨603651115, 603979776⟩, true, 26, 26⟩,
     ⟨⟨4074645268, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨19316836180, 19327352832⟩, false, 31, 31⟩], 18⟩

theorem row12r19672_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46412754706 46438023168 :=
  path (face J) hinv route12r19672 (by decide +kernel)

end CollatzConjecture.UnifiedTernary19683Rows1112
