import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-6561 lines on row (2,13): 88 new classes

Formalizes the 88 new exact face-price Bottom-helper paths of
n-388fc8e6a2 on row (2,13) (t list in note.md, mod 6561), each
at every Unified rank `WalletUnifiedResidual.V J`, via anton's
landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 88 whole ternary progressions only (each 1/6561
of the row parameter, not lifts of the 365 mod-2187 classes,
whose 1095 lifts are excluded; parents t=147, 1737, 1791 mod 2187 have all three lifts paid by separate
certificates, no mod-2187 certificate): no whole row is closed,
neither callback is discharged, and Collatz itself remains open.
Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Binary overlap not computed, no net coverage
claimed. -/

namespace CollatzConjecture.UnifiedTernary6561Row13
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,13), `t = 4 + 6561z`: buyer `23097106 + 30958682112z`. -/
def route13r4 : Chain :=
  ⟨⟨23097106, 30958682112⟩, 19,
    [⟨⟨2281195, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨106930, 143327232⟩, true, 16, 16⟩,
     ⟨⟨3604852, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r4_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23097106 30958682112 :=
  path (face J) hinv route13r4 (by decide +kernel)

/-- Row (2,13), `t = 56 + 6561z`: buyer `268463890 + 30958682112z`. -/
def route13r56 : Chain :=
  ⟨⟨268463890, 30958682112⟩, 19,
    [⟨⟨70706539, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨41900212, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨167600683, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r56_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 268463890 30958682112 :=
  path (face J) hinv route13r56 (by decide +kernel)

/-- Row (2,13), `t = 147 + 6561z`: buyer `697855762 + 30958682112z`. -/
def route13r147 : Chain :=
  ⟨⟨697855762, 30958682112⟩, 19,
    [⟨⟨620316235, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨435667915, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨367594804, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 697855762 30958682112 :=
  path (face J) hinv route13r147 (by decide +kernel)

/-- Row (2,13), `t = 278 + 6561z`: buyer `1315991314 + 30958682112z`. -/
def route13r278 : Chain :=
  ⟨⟨1315991314, 30958682112⟩, 19,
    [⟨⟨821566900, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨462131380, 10871635968⟩, false, 27, 27⟩], 19⟩

theorem row13r278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1315991314 30958682112 :=
  path (face J) hinv route13r278 (by decide +kernel)

/-- Row (2,13), `t = 382 + 6561z`: buyer `1806724882 + 30958682112z`. -/
def route13r382 : Chain :=
  ⟨⟨1806724882, 30958682112⟩, 19,
    [⟨⟨563964715, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨52871698, 905969664⟩, true, 25, 25⟩,
     ⟨⟨1268920882, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨317230228, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨563964724, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r382_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1806724882 30958682112 :=
  path (face J) hinv route13r382 (by decide +kernel)

/-- Row (2,13), `t = 571 + 6561z`: buyer `2698538770 + 30958682112z`. -/
def route13r571 : Chain :=
  ⟨⟨2698538770, 30958682112⟩, 19,
    [⟨⟨266522347, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1066089394, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1684684468, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r571_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2698538770 30958682112 :=
  path (face J) hinv route13r571 (by decide +kernel)

/-- Row (2,13), `t = 662 + 6561z`: buyer `3127930642 + 30958682112z`. -/
def route13r662 : Chain :=
  ⟨⟨3127930642, 30958682112⟩, 19,
    [⟨⟨2639191474, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨1952751691, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1952751700, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3127930642 30958682112 :=
  path (face J) hinv route13r662 (by decide +kernel)

/-- Row (2,13), `t = 684 + 6561z`: buyer `3231739666 + 30958682112z`. -/
def route13r684 : Chain :=
  ⟨⟨3231739666, 30958682112⟩, 19,
    [⟨⟨89770546, 859963392⟩, true, 17, 17⟩,
     ⟨⟨2017559314, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨957552571, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨718164370, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3231739666 30958682112 :=
  path (face J) hinv route13r684 (by decide +kernel)

/-- Row (2,13), `t = 1007 + 6561z`: buyer `4755844882 + 30958682112z`. -/
def route13r1007 : Chain :=
  ⟨⟨4755844882, 30958682112⟩, 19,
    [⟨⟨742262635, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨2969050546, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1670090932, 10871635968⟩, false, 27, 27⟩], 19⟩

theorem row13r1007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4755844882 30958682112 :=
  path (face J) hinv route13r1007 (by decide +kernel)

/-- Row (2,13), `t = 1192 + 6561z`: buyer `5628784402 + 30958682112z`. -/
def route13r1192 : Chain :=
  ⟨⟨5628784402, 30958682112⟩, 19,
    [⟨⟨1757011186, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨3335575924, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨1482478228, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3514022443, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨1757011195, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r1192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5628784402 30958682112 :=
  path (face J) hinv route13r1192 (by decide +kernel)

/-- Row (2,13), `t = 1280 + 6561z`: buyer `6044020498 + 30958682112z`. -/
def route13r1280 : Chain :=
  ⟨⟨6044020498, 30958682112⟩, 19,
    [⟨⟨2122454386, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨471656530, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r1280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6044020498 30958682112 :=
  path (face J) hinv route13r1280 (by decide +kernel)

/-- Row (2,13), `t = 1441 + 6561z`: buyer `6803713810 + 30958682112z`. -/
def route13r1441 : Chain :=
  ⟨⟨6803713810, 30958682112⟩, 19,
    [⟨⟨530940628, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1061881300, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4247525035, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r1441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6803713810 30958682112 :=
  path (face J) hinv route13r1441 (by decide +kernel)

/-- Row (2,13), `t = 1585 + 6561z`: buyer `7483191058 + 30958682112z`. -/
def route13r1585 : Chain :=
  ⟨⟨7483191058, 30958682112⟩, 19,
    [⟨⟨6313942450, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨2627842123, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨2335859668, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r1585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7483191058 30958682112 :=
  path (face J) hinv route13r1585 (by decide +kernel)

/-- Row (2,13), `t = 1618 + 6561z`: buyer `7638904594 + 30958682112z`. -/
def route13r1618 : Chain :=
  ⟨⟨7638904594, 30958682112⟩, 19,
    [⟨⟨596116315, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨2384465266, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨62871643, 254803968⟩, true, 20, 20⟩,
     ⟨⟨7153395796, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r1618_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7638904594 30958682112 :=
  path (face J) hinv route13r1618 (by decide +kernel)

/-- Row (2,13), `t = 1620 + 6561z`: buyer `7648341778 + 30958682112z`. -/
def route13r1620 : Chain :=
  ⟨⟨7648341778, 30958682112⟩, 19,
    [⟨⟨212453938, 859963392⟩, true, 17, 17⟩,
     ⟨⟨1274723659, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨4774822219, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2387411218, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1699631506, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r1620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7648341778 30958682112 :=
  path (face J) hinv route13r1620 (by decide +kernel)

/-- Row (2,13), `t = 1623 + 6561z`: buyer `7662497554 + 30958682112z`. -/
def route13r1623 : Chain :=
  ⟨⟨7662497554, 30958682112⟩, 19,
    [⟨⟨4783659499, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r1623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7662497554 30958682112 :=
  path (face J) hinv route13r1623 (by decide +kernel)

/-- Row (2,13), `t = 1724 + 6561z`: buyer `8139075346 + 30958682112z`. -/
def route13r1724 : Chain :=
  ⟨⟨8139075346, 30958682112⟩, 19,
    [⟨⟨5081184667, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r1724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8139075346 30958682112 :=
  path (face J) hinv route13r1724 (by decide +kernel)

/-- Row (2,13), `t = 1736 + 6561z`: buyer `8195698450 + 30958682112z`. -/
def route13r1736 : Chain :=
  ⟨⟨8195698450, 30958682112⟩, 19,
    [⟨⟨2558267092, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2878050484, 10871635968⟩, false, 27, 27⟩], 19⟩

theorem row13r1736_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8195698450 30958682112 :=
  path (face J) hinv route13r1736 (by decide +kernel)

/-- Row (2,13), `t = 1737 + 6561z`: buyer `8200417042 + 30958682112z`. -/
def route13r1737 : Chain :=
  ⟨⟨8200417042, 30958682112⟩, 19,
    [⟨⟨227789362, 859963392⟩, true, 17, 17⟩,
     ⟨⟨319967506, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨5759415154, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨2559739924, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨1822314898, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r1737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8200417042 30958682112 :=
  path (face J) hinv route13r1737 (by decide +kernel)

/-- Row (2,13), `t = 1767 + 6561z`: buyer `8341974802 + 30958682112z`. -/
def route13r1767 : Chain :=
  ⟨⟨8341974802, 30958682112⟩, 19,
    [⟨⟨7415088715, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨488236267, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1810324, 6718464⟩, true, 10, 10⟩,
     ⟨⟨2603926900, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r1767_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8341974802 30958682112 :=
  path (face J) hinv route13r1767 (by decide +kernel)

/-- Row (2,13), `t = 1791 + 6561z`: buyer `8455221010 + 30958682112z`. -/
def route13r1791 : Chain :=
  ⟨⟨8455221010, 30958682112⟩, 19,
    [⟨⟨234867250, 859963392⟩, true, 17, 17⟩,
     ⟨⟨329909554, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨989728660, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨1878938002, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r1791_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8455221010 30958682112 :=
  path (face J) hinv route13r1791 (by decide +kernel)

/-- Row (2,13), `t = 1956 + 6561z`: buyer `9233788690 + 30958682112z`. -/
def route13r1956 : Chain :=
  ⟨⟨9233788690, 30958682112⟩, 19,
    [⟨⟨8207812171, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨75998251, 254803968⟩, false, 20, 20⟩,
     ⟨⟨667954, 2239488⟩, true, 10, 10⟩,
     ⟨⟨5764608820, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r1956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9233788690 30958682112 :=
  path (face J) hinv route13r1956 (by decide +kernel)

/-- Row (2,13), `t = 2018 + 6561z`: buyer `9526341394 + 30958682112z`. -/
def route13r2018 : Chain :=
  ⟨⟨9526341394, 30958682112⟩, 19,
    [⟨⟨3345327019, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨8467859467, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨705654955, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨743406004, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r2018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9526341394 30958682112 :=
  path (face J) hinv route13r2018 (by decide +kernel)

/-- Row (2,13), `t = 2019 + 6561z`: buyer `9531059986 + 30958682112z`. -/
def route13r2019 : Chain :=
  ⟨⟨9531059986, 30958682112⟩, 19,
    [⟨⟨8472053323, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨4765530034, 15479341056⟩, false, 18, 18⟩,
     ⟨⟨1487548468, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨29416852, 95551488⟩, false, 17, 17⟩,
     ⟨⟨8925290740, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r2019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9531059986 30958682112 :=
  path (face J) hinv route13r2019 (by decide +kernel)

/-- Row (2,13), `t = 2093 + 6561z`: buyer `9880235794 + 30958682112z`. -/
def route13r2093 : Chain :=
  ⟨⟨9880235794, 30958682112⟩, 19,
    [⟨⟨5854954546, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨578267083, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨1463738644, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨3084091282, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r2093_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9880235794 30958682112 :=
  path (face J) hinv route13r2093 (by decide +kernel)

/-- Row (2,13), `t = 2107 + 6561z`: buyer `9946296082 + 30958682112z`. -/
def route13r2107 : Chain :=
  ⟨⟨9946296082, 30958682112⟩, 19,
    [⟨⟨6209423668, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨30698443, 95551488⟩, false, 17, 17⟩,
     ⟨⟨9314135515, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r2107_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9946296082 30958682112 :=
  path (face J) hinv route13r2107 (by decide +kernel)

/-- Row (2,13), `t = 2179 + 6561z`: buyer `10286034706 + 30958682112z`. -/
def route13r2179 : Chain :=
  ⟨⟨10286034706, 30958682112⟩, 19,
    [⟨⟨5418158194, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6421520827, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r2179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10286034706 30958682112 :=
  path (face J) hinv route13r2179 (by decide +kernel)

/-- Row (2,13), `t = 2270 + 6561z`: buyer `10715426578 + 30958682112z`. -/
def route13r2270 : Chain :=
  ⟨⟨10715426578, 30958682112⟩, 19,
    [⟨⟨6689588059, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r2270_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10715426578 30958682112 :=
  path (face J) hinv route13r2270 (by decide +kernel)

/-- Row (2,13), `t = 2301 + 6561z`: buyer `10861702930 + 30958682112z`. -/
def route13r2301 : Chain :=
  ⟨⟨10861702930, 30958682112⟩, 19,
    [⟨⟨9164561842, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨2542840372, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6780907540, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨804570571, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨6780907666, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3814260562, 10871635968⟩, false, 27, 27⟩], 19⟩

theorem row13r2301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10861702930 30958682112 :=
  path (face J) hinv route13r2301 (by decide +kernel)

/-- Row (2,13), `t = 2320 + 6561z`: buyer `10951356178 + 30958682112z`. -/
def route13r2320 : Chain :=
  ⟨⟨10951356178, 30958682112⟩, 19,
    [⟨⟨3845743732, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨6836877748, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r2320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10951356178 30958682112 :=
  path (face J) hinv route13r2320 (by decide +kernel)

/-- Row (2,13), `t = 2334 + 6561z`: buyer `11017416466 + 30958682112z`. -/
def route13r2334 : Chain :=
  ⟨⟨11017416466, 30958682112⟩, 19,
    [⟨⟨9793259083, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨22669579, 63700992⟩, true, 18, 18⟩,
     ⟨⟨3439059508, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨5803412788, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r2334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11017416466 30958682112 :=
  path (face J) hinv route13r2334 (by decide +kernel)

/-- Row (2,13), `t = 2405 + 6561z`: buyer `11352436498 + 30958682112z`. -/
def route13r2405 : Chain :=
  ⟨⟨11352436498, 30958682112⟩, 19,
    [⟨⟨1993294747, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1771817419, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3986589547, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1121228299, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨1771817554, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r2405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11352436498 30958682112 :=
  path (face J) hinv route13r2405 (by decide +kernel)

/-- Row (2,13), `t = 2486 + 6561z`: buyer `11734642450 + 30958682112z`. -/
def route13r2486 : Chain :=
  ⟨⟨11734642450, 30958682112⟩, 19,
    [⟨⟨3090605419, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨3662939755, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r2486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11734642450 30958682112 :=
  path (face J) hinv route13r2486 (by decide +kernel)

/-- Row (2,13), `t = 2774 + 6561z`: buyer `13093596946 + 30958682112z`. -/
def route13r2774 : Chain :=
  ⟨⟨13093596946, 30958682112⟩, 19,
    [⟨⟨1149506452, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨2043567028, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r2774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13093596946 30958682112 :=
  path (face J) hinv route13r2774 (by decide +kernel)

/-- Row (2,13), `t = 2821 + 6561z`: buyer `13315370770 + 30958682112z`. -/
def route13r2821 : Chain :=
  ⟨⟨13315370770, 30958682112⟩, 19,
    [⟨⟨4156360210, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨12469080754, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨624158011, 1451188224⟩, true, 13, 13⟩,
     ⟨⟨3117270187, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨12469080628, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r2821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13315370770 30958682112 :=
  path (face J) hinv route13r2821 (by decide +kernel)

/-- Row (2,13), `t = 2840 + 6561z`: buyer `13405024018 + 30958682112z`. -/
def route13r2840 : Chain :=
  ⟨⟨13405024018, 30958682112⟩, 19,
    [⟨⟨11310489010, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨6276517867, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨2092172635, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨5655244564, 13060694016⟩, true, 13, 13⟩,
     ⟨⟨2092172491, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨2353694203, 5435817984⟩, false, 26, 26⟩], 19⟩

theorem row13r2840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13405024018 30958682112 :=
  path (face J) hinv route13r2840 (by decide +kernel)

/-- Row (2,13), `t = 2869 + 6561z`: buyer `13541863186 + 30958682112z`. -/
def route13r2869 : Chain :=
  ⟨⟨13541863186, 30958682112⟩, 19,
    [⟨⟨3170294443, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨1337467915, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨297215092, 679477248⟩, true, 23, 23⟩,
     ⟨⟨132095602, 301989888⟩, false, 25, 25⟩,
     ⟨⟨12681177778, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r2869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13541863186 30958682112 :=
  path (face J) hinv route13r2869 (by decide +kernel)

/-- Row (2,13), `t = 2871 + 6561z`: buyer `13551300370 + 30958682112z`. -/
def route13r2871 : Chain :=
  ⟨⟨13551300370, 30958682112⟩, 19,
    [⟨⟨376425010, 859963392⟩, true, 17, 17⟩,
     ⟨⟨264375316, 603979776⟩, true, 26, 26⟩,
     ⟨⟨793125874, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨2379377620, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨3011400082, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r2871_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13551300370 30958682112 :=
  path (face J) hinv route13r2871 (by decide +kernel)

/-- Row (2,13), `t = 3068 + 6561z`: buyer `14480862994 + 30958682112z`. -/
def route13r3068 : Chain :=
  ⟨⟨14480862994, 30958682112⟩, 19,
    [⟨⟨10170372907, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1130041387, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨2260082836, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨9040331476, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r3068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14480862994 30958682112 :=
  path (face J) hinv route13r3068 (by decide +kernel)

/-- Row (2,13), `t = 3152 + 6561z`: buyer `14877224722 + 30958682112z`. -/
def route13r3152 : Chain :=
  ⟨⟨14877224722, 30958682112⟩, 19,
    [⟨⟨2612187604, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1160972299, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨4643889076, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r3152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14877224722 30958682112 :=
  path (face J) hinv route13r3152 (by decide +kernel)

/-- Row (2,13), `t = 3251 + 6561z`: buyer `15344365330 + 30958682112z`. -/
def route13r3251 : Chain :=
  ⟨⟨15344365330, 30958682112⟩, 19,
    [⟨⟨9579411730, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r3251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15344365330 30958682112 :=
  path (face J) hinv route13r3251 (by decide +kernel)

/-- Row (2,13), `t = 3296 + 6561z`: buyer `15556701970 + 30958682112z`. -/
def route13r3296 : Chain :=
  ⟨⟨15556701970, 30958682112⟩, 19,
    [⟨⟨8194476754, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨1820994868, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨128038699, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1536464395, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨4855986226, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r3296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15556701970 30958682112 :=
  path (face J) hinv route13r3296 (by decide +kernel)

/-- Row (2,13), `t = 3322 + 6561z`: buyer `15679385362 + 30958682112z`. -/
def route13r3322 : Chain :=
  ⟨⟨15679385362, 30958682112⟩, 19,
    [⟨⟨1376516683, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨48393163, 95551488⟩, false, 17, 17⟩,
     ⟨⟨1223570386, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9788563090, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r3322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15679385362 30958682112 :=
  path (face J) hinv route13r3322 (by decide +kernel)

/-- Row (2,13), `t = 3473 + 6561z`: buyer `16391892754 + 30958682112z`. -/
def route13r3473 : Chain :=
  ⟨⟨16391892754, 30958682112⟩, 19,
    [⟨⟨10233377947, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r3473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16391892754 30958682112 :=
  path (face J) hinv route13r3473 (by decide +kernel)

/-- Row (2,13), `t = 3587 + 6561z`: buyer `16929812242 + 30958682112z`. -/
def route13r3587 : Chain :=
  ⟨⟨16929812242, 30958682112⟩, 19,
    [⟨⟨5284599211, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨52252507, 95551488⟩, true, 17, 17⟩,
     ⟨⟨2972587060, 5435817984⟩, false, 26, 26⟩], 19⟩

theorem row13r3587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16929812242 30958682112 :=
  path (face J) hinv route13r3587 (by decide +kernel)

/-- Row (2,13), `t = 3665 + 6561z`: buyer `17297862418 + 30958682112z`. -/
def route13r3665 : Chain :=
  ⟨⟨17297862418, 30958682112⟩, 19,
    [⟨⟨10798970347, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r3665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17297862418 30958682112 :=
  path (face J) hinv route13r3665 (by decide +kernel)

/-- Row (2,13), `t = 3800 + 6561z`: buyer `17934872338 + 30958682112z`. -/
def route13r3800 : Chain :=
  ⟨⟨17934872338, 30958682112⟩, 19,
    [⟨⟨5598326251, 9663676416⟩, true, 30, 30⟩], 19⟩

theorem row13r3800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17934872338 30958682112 :=
  path (face J) hinv route13r3800 (by decide +kernel)

/-- Row (2,13), `t = 3924 + 6561z`: buyer `18519977746 + 30958682112z`. -/
def route13r3924 : Chain :=
  ⟨⟨18519977746, 30958682112⟩, 19,
    [⟨⟨514443826, 859963392⟩, true, 17, 17⟩,
     ⟨⟨14633068978, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨16462202644, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2890482580, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨18085915, 30233088⟩, true, 9, 9⟩,
     ⟨⟨4115550610, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r3924_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18519977746 30958682112 :=
  path (face J) hinv route13r3924 (by decide +kernel)

/-- Row (2,13), `t = 3938 + 6561z`: buyer `18586038034 + 30958682112z`. -/
def route13r3938 : Chain :=
  ⟨⟨18586038034, 30958682112⟩, 19,
    [⟨⟨15681969586, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨8702379028, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3671316244, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨407924011, 679477248⟩, true, 23, 23⟩,
     ⟨⟨11603172043, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r3938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18586038034 30958682112 :=
  path (face J) hinv route13r3938 (by decide +kernel)

/-- Row (2,13), `t = 3978 + 6561z`: buyer `18774781714 + 30958682112z`. -/
def route13r3978 : Chain :=
  ⟨⟨18774781714, 30958682112⟩, 19,
    [⟨⟨521521714, 859963392⟩, true, 17, 17⟩,
     ⟨⟨1564565140, 2579890176⟩, false, 17, 17⟩,
     ⟨⟨5860501876, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1236199636, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨4172173714, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r3978_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18774781714 30958682112 :=
  path (face J) hinv route13r3978 (by decide +kernel)

/-- Row (2,13), `t = 4024 + 6561z`: buyer `18991836946 + 30958682112z`. -/
def route13r4024 : Chain :=
  ⟨⟨18991836946, 30958682112⟩, 19,
    [⟨⟨1482063787, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨937868500, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨17784765460, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r4024_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18991836946 30958682112 :=
  path (face J) hinv route13r4024 (by decide +kernel)

/-- Row (2,13), `t = 4155 + 6561z`: buyer `19609972498 + 30958682112z`. -/
def route13r4155 : Chain :=
  ⟨⟨19609972498, 30958682112⟩, 19,
    [⟨⟨765150580, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨10087435, 15925248⟩, false, 16, 16⟩,
     ⟨⟨1721588779, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨4590903412, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨13772710450, 21743271936⟩, false, 28, 28⟩], 19⟩

theorem row13r4155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19609972498 30958682112 :=
  path (face J) hinv route13r4155 (by decide +kernel)

/-- Row (2,13), `t = 4211 + 6561z`: buyer `19874213650 + 30958682112z`. -/
def route13r4211 : Chain :=
  ⟨⟨19874213650, 30958682112⟩, 19,
    [⟨⟨7851541195, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨12407373739, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r4211_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19874213650 30958682112 :=
  path (face J) hinv route13r4211 (by decide +kernel)

/-- Row (2,13), `t = 4271 + 6561z`: buyer `20157329170 + 30958682112z`. -/
def route13r4271 : Chain :=
  ⟨⟨20157329170, 30958682112⟩, 19,
    [⟨⟨7963389298, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨2359522738, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨12584121364, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r4271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20157329170 30958682112 :=
  path (face J) hinv route13r4271 (by decide +kernel)

/-- Row (2,13), `t = 4312 + 6561z`: buyer `20350791442 + 30958682112z`. -/
def route13r4312 : Chain :=
  ⟨⟨20350791442, 30958682112⟩, 19,
    [⟨⟨12704898907, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r4312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20350791442 30958682112 :=
  path (face J) hinv route13r4312 (by decide +kernel)

/-- Row (2,13), `t = 4453 + 6561z`: buyer `21016112914 + 30958682112z`. -/
def route13r4453 : Chain :=
  ⟨⟨21016112914, 30958682112⟩, 19,
    [⟨⟨17732345266, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨13120255819, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13120255828, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r4453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21016112914 30958682112 :=
  path (face J) hinv route13r4453 (by decide +kernel)

/-- Row (2,13), `t = 4488 + 6561z`: buyer `21181263634 + 30958682112z`. -/
def route13r4488 : Chain :=
  ⟨⟨21181263634, 30958682112⟩, 19,
    [⟨⟨17871691186, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨4958759476, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨6611679307, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨7438139218, 10871635968⟩, false, 27, 27⟩], 19⟩

theorem row13r4488_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21181263634 30958682112 :=
  path (face J) hinv route13r4488 (by decide +kernel)

/-- Row (2,13), `t = 4494 + 6561z`: buyer `21209575186 + 30958682112z`. -/
def route13r4494 : Chain :=
  ⟨⟨21209575186, 30958682112⟩, 19,
    [⟨⟨18852955723, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨13241033371, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r4494_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21209575186 30958682112 :=
  path (face J) hinv route13r4494 (by decide +kernel)

/-- Row (2,13), `t = 4521 + 6561z`: buyer `21336977170 + 30958682112z`. -/
def route13r4521 : Chain :=
  ⟨⟨21336977170, 30958682112⟩, 19,
    [⟨⟨18966201931, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨14985640882, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨9001537300, 13060694016⟩, false, 13, 13⟩,
     ⟨⟨6660284923, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨11239230772, 16307453952⟩, false, 26, 26⟩], 19⟩

theorem row13r4521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21336977170 30958682112 :=
  path (face J) hinv route13r4521 (by decide +kernel)

/-- Row (2,13), `t = 4616 + 6561z`: buyer `21785243410 + 30958682112z`. -/
def route13r4616 : Chain :=
  ⟨⟨21785243410, 30958682112⟩, 19,
    [⟨⟨717209659, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨13600420210, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r4616_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21785243410 30958682112 :=
  path (face J) hinv route13r4616 (by decide +kernel)

/-- Row (2,13), `t = 4676 + 6561z`: buyer `22068358930 + 30958682112z`. -/
def route13r4676 : Chain :=
  ⟨⟨22068358930, 30958682112⟩, 19,
    [⟨⟨8718364018, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1634693275, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨1937414251, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨5166437995, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨13777167835, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r4676_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22068358930 30958682112 :=
  path (face J) hinv route13r4676 (by decide +kernel)

/-- Row (2,13), `t = 4681 + 6561z`: buyer `22091951890 + 30958682112z`. -/
def route13r4681 : Chain :=
  ⟨⟨22091951890, 30958682112⟩, 19,
    [⟨⟨5818456459, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨6895948402, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r4681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22091951890 30958682112 :=
  path (face J) hinv route13r4681 (by decide +kernel)

/-- Row (2,13), `t = 4811 + 6561z`: buyer `22705368850 + 30958682112z`. -/
def route13r4811 : Chain :=
  ⟨⟨22705368850, 30958682112⟩, 19,
    [⟨⟨4485011131, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨11960029684, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3543712498, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r4811_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22705368850 30958682112 :=
  path (face J) hinv route13r4811 (by decide +kernel)

/-- Row (2,13), `t = 4858 + 6561z`: buyer `22927142674 + 30958682112z`. -/
def route13r4858 : Chain :=
  ⟨⟨22927142674, 30958682112⟩, 19,
    [⟨⟨14313302299, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r4858_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22927142674 30958682112 :=
  path (face J) hinv route13r4858 (by decide +kernel)

/-- Row (2,13), `t = 4863 + 6561z`: buyer `22950735634 + 30958682112z`. -/
def route13r4863 : Chain :=
  ⟨⟨22950735634, 30958682112⟩, 19,
    [⟨⟨21492046891, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨7164015634, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r4863_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22950735634 30958682112 :=
  path (face J) hinv route13r4863 (by decide +kernel)

/-- Row (2,13), `t = 4892 + 6561z`: buyer `23087574802 + 30958682112z`. -/
def route13r4892 : Chain :=
  ⟨⟨23087574802, 30958682112⟩, 19,
    [⟨⟨4560508603, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨7206729643, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r4892_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23087574802 30958682112 :=
  path (face J) hinv route13r4892 (by decide +kernel)

/-- Row (2,13), `t = 4949 + 6561z`: buyer `23356534546 + 30958682112z`. -/
def route13r4949 : Chain :=
  ⟨⟨23356534546, 30958682112⟩, 19,
    [⟨⟨19707076018, 26121388032⟩, false, 14, 14⟩,
     ⟨⟨14581369522, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14581369684, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2050505812, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨3645343252, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨341750827, 452984832⟩, true, 24, 24⟩,
     ⟨⟨14581369531, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r4949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23356534546 30958682112 :=
  path (face J) hinv route13r4949 (by decide +kernel)

/-- Row (2,13), `t = 5014 + 6561z`: buyer `23663243026 + 30958682112z`. -/
def route13r5014 : Chain :=
  ⟨⟨23663243026, 30958682112⟩, 19,
    [⟨⟨7386423058, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨6232294459, 8153726976⟩, false, 25, 25⟩], 19⟩

theorem row13r5014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23663243026 30958682112 :=
  path (face J) hinv route13r5014 (by decide +kernel)

/-- Row (2,13), `t = 5027 + 6561z`: buyer `23724584722 + 30958682112z`. -/
def route13r5027 : Chain :=
  ⟨⟨23724584722, 30958682112⟩, 19,
    [⟨⟨11108356084, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨7405570738, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨925696306, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨4165633531, 5435817984⟩, false, 26, 26⟩], 19⟩

theorem row13r5027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23724584722 30958682112 :=
  path (face J) hinv route13r5027 (by decide +kernel)

/-- Row (2,13), `t = 5056 + 6561z`: buyer `23861423890 + 30958682112z`. -/
def route13r5056 : Chain :=
  ⟨⟨23861423890, 30958682112⟩, 19,
    [⟨⟨5586213547, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4602898, 5971968⟩, true, 13, 13⟩,
     ⟨⟨3724142356, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨22344854194, 28991029248⟩, false, 30, 30⟩], 19⟩

theorem row13r5056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23861423890 30958682112 :=
  path (face J) hinv route13r5056 (by decide +kernel)

/-- Row (2,13), `t = 5180 + 6561z`: buyer `24446529298 + 30958682112z`. -/
def route13r5180 : Chain :=
  ⟨⟨24446529298, 30958682112⟩, 19,
    [⟨⟨4292394715, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨804824011, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨3815461972, 4831838208⟩, false, 29, 29⟩], 19⟩

theorem row13r5180_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24446529298 30958682112 :=
  path (face J) hinv route13r5180 (by decide +kernel)

/-- Row (2,13), `t = 5276 + 6561z`: buyer `24899514130 + 30958682112z`. -/
def route13r5276 : Chain :=
  ⟨⟨24899514130, 30958682112⟩, 19,
    [⟨⟨7772322043, 9663676416⟩, true, 30, 30⟩], 19⟩

theorem row13r5276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 24899514130 30958682112 :=
  path (face J) hinv route13r5276 (by decide +kernel)

/-- Row (2,13), `t = 5323 + 6561z`: buyer `25121287954 + 30958682112z`. -/
def route13r5323 : Chain :=
  ⟨⟨25121287954, 30958682112⟩, 19,
    [⟨⟨4410870859, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨23524644628, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨15683096395, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r5323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25121287954 30958682112 :=
  path (face J) hinv route13r5323 (by decide +kernel)

/-- Row (2,13), `t = 5414 + 6561z`: buyer `25550679826 + 30958682112z`. -/
def route13r5414 : Chain :=
  ⟨⟨25550679826, 30958682112⟩, 19,
    [⟨⟨15951163627, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r5414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 25550679826 30958682112 :=
  path (face J) hinv route13r5414 (by decide +kernel)

/-- Row (2,13), `t = 5558 + 6561z`: buyer `26230157074 + 30958682112z`. -/
def route13r5558 : Chain :=
  ⟨⟨26230157074, 30958682112⟩, 19,
    [⟨⟨7771898386, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨18422277652, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨10362531250, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨971487307, 1146617856⟩, true, 19, 19⟩,
     ⟨⟨5181265684, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨8187678964, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r5558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26230157074 30958682112 :=
  path (face J) hinv route13r5558 (by decide +kernel)

/-- Row (2,13), `t = 5819 + 6561z`: buyer `27461709586 + 30958682112z`. -/
def route13r5819 : Chain :=
  ⟨⟨27461709586, 30958682112⟩, 19,
    [⟨⟨16273605682, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨113011147, 127401984⟩, true, 19, 19⟩,
     ⟨⟨4068401428, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨17144210098, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r5819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27461709586 30958682112 :=
  path (face J) hinv route13r5819 (by decide +kernel)

/-- Row (2,13), `t = 5838 + 6561z`: buyer `27551362834 + 30958682112z`. -/
def route13r5838 : Chain :=
  ⟨⟨27551362834, 30958682112⟩, 19,
    [⟨⟨17200180171, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2040841675, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨4300045012, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17200180180, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r5838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27551362834 30958682112 :=
  path (face J) hinv route13r5838 (by decide +kernel)

/-- Row (2,13), `t = 5879 + 6561z`: buyer `27744825106 + 30958682112z`. -/
def route13r5879 : Chain :=
  ⟨⟨27744825106, 30958682112⟩, 19,
    [⟨⟨17320957723, 19327352832⟩, true, 31, 31⟩], 19⟩

theorem row13r5879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27744825106 30958682112 :=
  path (face J) hinv route13r5879 (by decide +kernel)

/-- Row (2,13), `t = 5994 + 6561z`: buyer `28287463186 + 30958682112z`. -/
def route13r5994 : Chain :=
  ⟨⟨28287463186, 30958682112⟩, 19,
    [⟨⟨785762866, 859963392⟩, true, 17, 17⟩,
     ⟨⟨26489586196, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨3725098075, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨785762875, 859963392⟩, false, 17, 17⟩,
     ⟨⟨17659723636, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6286102930, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r5994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28287463186 30958682112 :=
  path (face J) hinv route13r5994 (by decide +kernel)

/-- Row (2,13), `t = 6001 + 6561z`: buyer `28320493330 + 30958682112z`. -/
def route13r6001 : Chain :=
  ⟨⟨28320493330, 30958682112⟩, 19,
    [⟨⟨19890387604, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨4420086130, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨17680344562, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r6001_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28320493330 30958682112 :=
  path (face J) hinv route13r6001 (by decide +kernel)

/-- Row (2,13), `t = 6061 + 6561z`: buyer `28603608850 + 30958682112z`. -/
def route13r6061 : Chain :=
  ⟨⟨28603608850, 30958682112⟩, 19,
    [⟨⟨17857092187, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r6061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28603608850 30958682112 :=
  path (face J) hinv route13r6061 (by decide +kernel)

/-- Row (2,13), `t = 6092 + 6561z`: buyer `28749885202 + 30958682112z`. -/
def route13r6092 : Chain :=
  ⟨⟨28749885202, 30958682112⟩, 19,
    [⟨⟨6730654420, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨177468427, 191102976⟩, false, 18, 18⟩,
     ⟨⟨17948411794, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r6092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28749885202 30958682112 :=
  path (face J) hinv route13r6092 (by decide +kernel)

/-- Row (2,13), `t = 6111 + 6561z`: buyer `28839538450 + 30958682112z`. -/
def route13r6111 : Chain :=
  ⟨⟨28839538450, 30958682112⟩, 19,
    [⟨⟨801098290, 859963392⟩, true, 17, 17⟩,
     ⟨⟨2250547732, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨44505460, 47775744⟩, false, 16, 16⟩,
     ⟨⟨2531866132, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨6408786322, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r6111_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 28839538450 30958682112 :=
  path (face J) hinv route13r6111 (by decide +kernel)

/-- Row (2,13), `t = 6165 + 6561z`: buyer `29094342418 + 30958682112z`. -/
def route13r6165 : Chain :=
  ⟨⟨29094342418, 30958682112⟩, 19,
    [⟨⟨808176178, 859963392⟩, true, 17, 17⟩,
     ⟨⟨11494061227, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨4540863691, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3405647764, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨6465409426, 6879707136⟩, false, 20, 20⟩], 19⟩

theorem row13r6165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29094342418 30958682112 :=
  path (face J) hinv route13r6165 (by decide +kernel)

/-- Row (2,13), `t = 6243 + 6561z`: buyer `29462392594 + 30958682112z`. -/
def route13r6243 : Chain :=
  ⟨⟨29462392594, 30958682112⟩, 19,
    [⟨⟨18393226651, 19327352832⟩, false, 31, 31⟩], 19⟩

theorem row13r6243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 29462392594 30958682112 :=
  path (face J) hinv route13r6243 (by decide +kernel)

/-- Row (2,13), `t = 6365 + 6561z`: buyer `30038060818 + 30958682112z`. -/
def route13r6365 : Chain :=
  ⟨⟨30038060818, 30958682112⟩, 19,
    [⟨⟨4688153371, 4831838208⟩, true, 29, 29⟩], 19⟩

theorem row13r6365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30038060818 30958682112 :=
  path (face J) hinv route13r6365 (by decide +kernel)

/-- Row (2,13), `t = 6368 + 6561z`: buyer `30052216594 + 30958682112z`. -/
def route13r6368 : Chain :=
  ⟨⟨30052216594, 30958682112⟩, 19,
    [⟨⟨8904360466, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨9380725426, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨2345181364, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨293147659, 301989888⟩, false, 25, 25⟩,
     ⟨⟨29347867, 30233088⟩, true, 9, 9⟩,
     ⟨⟨9380725435, 9663676416⟩, false, 30, 30⟩], 19⟩

theorem row13r6368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30052216594 30958682112 :=
  path (face J) hinv route13r6368 (by decide +kernel)

/-- Row (2,13), `t = 6503 + 6561z`: buyer `30689226514 + 30958682112z`. -/
def route13r6503 : Chain :=
  ⟨⟨30689226514, 30958682112⟩, 19,
    [⟨⟨9093104146, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨4789783252, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨16165519282, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨378879346, 382205952⟩, false, 19, 19⟩,
     ⟨⟨5388506164, 5435817984⟩, false, 26, 26⟩], 19⟩

theorem row13r6503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30689226514 30958682112 :=
  path (face J) hinv route13r6503 (by decide +kernel)

end CollatzConjecture.UnifiedTernary6561Row13
