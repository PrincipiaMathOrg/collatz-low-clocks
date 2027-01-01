import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-729 lines on rows (2,13)-(2,15)

Formalizes the 54 exact face-price Bottom-helper paths of n-b3f8130e0a:
rows (2,13)-(2,15) at the listed `t (mod 729)` classes, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
54 whole ternary progressions only (27+13+14, each 1/729 of its row
parameter, not lifts of the mod-243 classes of n-1c4052e950): no whole
row is closed, neither callback is discharged, and Collatz itself
remains open. Unified Height-1 alone would not prove Collatz; other
Bottom floors remain. -/

namespace CollatzConjecture.UnifiedTernary729Rows1315
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,13), `t = 5 + 729z`: buyer `27815698 + 3439853568z`. -/
def route13r5 : Chain :=
  ⟨⟨27815698, 3439853568⟩, 19,
    [⟨⟨19535851, 2415919104⟩, true, 28, 28⟩], 19⟩

theorem row13r5_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27815698 3439853568 :=
  path (face J) hinv route13r5 (by decide +kernel)

/-- Row (2,13), `t = 9 + 729z`: buyer `46690066 + 3439853568z`. -/
def route13r9 : Chain :=
  ⟨⟨46690066, 3439853568⟩, 19,
    [⟨⟨1296946, 95551488⟩, true, 17, 17⟩,
     ⟨⟨8198002, 603979776⟩, true, 26, 26⟩,
     ⟨⟨41502484, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1152820, 84934656⟩, false, 20, 20⟩,
     ⟨⟨153883, 11337408⟩, true, 6, 6⟩,
     ⟨⟨45595, 3359232⟩, true, 9, 9⟩,
     ⟨⟨10375570, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r9_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 46690066 3439853568 :=
  path (face J) hinv route13r9 (by decide +kernel)

/-- Row (2,13), `t = 36 + 729z`: buyer `174092050 + 3439853568z`. -/
def route13r36 : Chain :=
  ⟨⟨174092050, 3439853568⟩, 19,
    [⟨⟨4835890, 95551488⟩, true, 17, 17⟩,
     ⟨⟨61135291, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨51582907, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨38687122, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r36_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174092050 3439853568 :=
  path (face J) hinv route13r36 (by decide +kernel)

/-- Row (2,13), `t = 81 + 729z`: buyer `386428690 + 3439853568z`. -/
def route13r81 : Chain :=
  ⟨⟨386428690, 3439853568⟩, 19,
    [⟨⟨10734130, 95551488⟩, true, 17, 17⟩,
     ⟨⟨135700651, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨57248587, 509607936⟩, false, 21, 21⟩,
     ⟨⟨377371, 3359232⟩, true, 9, 9⟩,
     ⟨⟨85873042, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r81_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 386428690 3439853568 :=
  path (face J) hinv route13r81 (by decide +kernel)

/-- Row (2,13), `t = 90 + 729z`: buyer `428896018 + 3439853568z`. -/
def route13r90 : Chain :=
  ⟨⟨428896018, 3439853568⟩, 19,
    [⟨⟨11913778, 95551488⟩, true, 17, 17⟩,
     ⟨⟨2353339, 18874368⟩, true, 21, 21⟩,
     ⟨⟨150613867, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨150613876, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨20683, 165888⟩, true, 11, 11⟩,
     ⟨⟨28240084, 226492416⟩, false, 23, 23⟩,
     ⟨⟨95310226, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r90_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 428896018 3439853568 :=
  path (face J) hinv route13r90 (by decide +kernel)

/-- Row (2,13), `t = 150 + 729z`: buyer `712011538 + 3439853568z`. -/
def route13r150 : Chain :=
  ⟨⟨712011538, 3439853568⟩, 19,
    [⟨⟨500068459, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 712011538 3439853568 :=
  path (face J) hinv route13r150 (by decide +kernel)

/-- Row (2,13), `t = 154 + 729z`: buyer `730885906 + 3439853568z`. -/
def route13r154 : Chain :=
  ⟨⟨730885906, 3439853568⟩, 19,
    [⟨⟨513324532, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨162419122, 764411904⟩, false, 20, 20⟩,
     ⟨⟨9023275, 42467328⟩, true, 19, 19⟩,
     ⟨⟨192496699, 905969664⟩, false, 25, 25⟩], 19⟩

theorem row13r154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 730885906 3439853568 :=
  path (face J) hinv route13r154 (by decide +kernel)

/-- Row (2,13), `t = 171 + 729z`: buyer `811101970 + 3439853568z`. -/
def route13r171 : Chain :=
  ⟨⟨811101970, 3439853568⟩, 19,
    [⟨⟨22530610, 95551488⟩, true, 17, 17⟩,
     ⟨⟨569662939, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨427246795, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨792091, 3359232⟩, true, 9, 9⟩,
     ⟨⟨180244882, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r171_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 811101970 3439853568 :=
  path (face J) hinv route13r171 (by decide +kernel)

/-- Row (2,13), `t = 198 + 729z`: buyer `938503954 + 3439853568z`. -/
def route13r198 : Chain :=
  ⟨⟨938503954, 3439853568⟩, 19,
    [⟨⟨26069554, 95551488⟩, true, 17, 17⟩,
     ⟨⟨164785330, 603979776⟩, false, 26, 26⟩,
     ⟨⟨208556434, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 938503954 3439853568 :=
  path (face J) hinv route13r198 (by decide +kernel)

/-- Row (2,13), `t = 223 + 729z`: buyer `1056468754 + 3439853568z`. -/
def route13r223 : Chain :=
  ⟨⟨1056468754, 3439853568⟩, 19,
    [⟨⟨741991771, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1056468754 3439853568 :=
  path (face J) hinv route13r223 (by decide +kernel)

/-- Row (2,13), `t = 252 + 729z`: buyer `1193307922 + 3439853568z`. -/
def route13r252 : Chain :=
  ⟨⟨1193307922, 3439853568⟩, 19,
    [⟨⟨33147442, 95551488⟩, true, 17, 17⟩,
     ⟨⟨99442324, 286654464⟩, false, 17, 17⟩,
     ⟨⟨209524564, 603979776⟩, true, 26, 26⟩,
     ⟨⟨57547, 165888⟩, false, 11, 11⟩,
     ⟨⟨13984084, 40310784⟩, false, 11, 11⟩,
     ⟨⟨314286994, 905969664⟩, false, 25, 25⟩,
     ⟨⟨265179538, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1193307922 3439853568 :=
  path (face J) hinv route13r252 (by decide +kernel)

/-- Row (2,13), `t = 296 + 729z`: buyer `1400925970 + 3439853568z`. -/
def route13r296 : Chain :=
  ⟨⟨1400925970, 3439853568⟩, 19,
    [⟨⟨138363058, 339738624⟩, true, 22, 22⟩,
     ⟨⟨983915083, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1400925970 3439853568 :=
  path (face J) hinv route13r296 (by decide +kernel)

/-- Row (2,13), `t = 343 + 729z`: buyer `1622699794 + 3439853568z`. -/
def route13r343 : Chain :=
  ⟨⟨1622699794, 3439853568⟩, 19,
    [⟨⟨320533291, 679477248⟩, true, 23, 23⟩,
     ⟨⟨854754994, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨40066642, 84934656⟩, true, 20, 20⟩,
     ⟨⟨360599986, 764411904⟩, true, 20, 20⟩,
     ⟨⟨284918482, 603979776⟩, false, 26, 26⟩], 19⟩

theorem row13r343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1622699794 3439853568 :=
  path (face J) hinv route13r343 (by decide +kernel)

/-- Row (2,13), `t = 390 + 729z`: buyer `1844473618 + 3439853568z`. -/
def route13r390 : Chain :=
  ⟨⟨1844473618, 3439853568⟩, 19,
    [⟨⟨1639532107, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨45542539, 84934656⟩, true, 20, 20⟩,
     ⟨⟨1295432875, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨971574580, 1811939328⟩, false, 26, 26⟩], 19⟩

theorem row13r390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1844473618 3439853568 :=
  path (face J) hinv route13r390 (by decide +kernel)

/-- Row (2,13), `t = 405 + 729z`: buyer `1915252498 + 3439853568z`. -/
def route13r405 : Chain :=
  ⟨⟨1915252498, 3439853568⟩, 19,
    [⟨⟨53201458, 95551488⟩, true, 17, 17⟩,
     ⟨⟨672571531, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1008857323, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨538664788, 967458816⟩, true, 14, 14⟩,
     ⟨⟨425611666, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r405_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1915252498 3439853568 :=
  path (face J) hinv route13r405 (by decide +kernel)

/-- Row (2,13), `t = 414 + 729z`: buyer `1957719826 + 3439853568z`. -/
def route13r414 : Chain :=
  ⟨⟨1957719826, 3439853568⟩, 19,
    [⟨⟨687484603, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨435048850, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1957719826 3439853568 :=
  path (face J) hinv route13r414 (by decide +kernel)

/-- Row (2,13), `t = 415 + 729z`: buyer `1962438418 + 3439853568z`. -/
def route13r415 : Chain :=
  ⟨⟨1962438418, 3439853568⟩, 19,
    [⟨⟨1550568628, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨387642196, 679477248⟩, true, 23, 23⟩,
     ⟨⟨12113812, 21233664⟩, false, 18, 18⟩,
     ⟨⟨1916443, 3359232⟩, true, 9, 9⟩,
     ⟨⟨689141611, 1207959552⟩, false, 27, 27⟩], 19⟩

theorem row13r415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1962438418 3439853568 :=
  path (face J) hinv route13r415 (by decide +kernel)

/-- Row (2,13), `t = 441 + 729z`: buyer `2085121810 + 3439853568z`. -/
def route13r441 : Chain :=
  ⟨⟨2085121810, 3439853568⟩, 19,
    [⟨⟨1464447691, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨463360402, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2085121810 3439853568 :=
  path (face J) hinv route13r441 (by decide +kernel)

/-- Row (2,13), `t = 446 + 729z`: buyer `2108714770 + 3439853568z`. -/
def route13r446 : Chain :=
  ⟨⟨2108714770, 3439853568⟩, 19,
    [⟨⟨277690834, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1481017780, 2415919104⟩, false, 28, 28⟩], 19⟩

theorem row13r446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2108714770 3439853568 :=
  path (face J) hinv route13r446 (by decide +kernel)

/-- Row (2,13), `t = 495 + 729z`: buyer `2339925778 + 3439853568z`. -/
def route13r495 : Chain :=
  ⟨⟨2339925778, 3439853568⟩, 19,
    [⟨⟨64997938, 95551488⟩, true, 17, 17⟩,
     ⟨⟨205425586, 301989888⟩, true, 25, 25⟩,
     ⟨⟨173327860, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1643404843, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨519983506, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2339925778 3439853568 :=
  path (face J) hinv route13r495 (by decide +kernel)

/-- Row (2,13), `t = 515 + 729z`: buyer `2434297618 + 3439853568z`. -/
def route13r515 : Chain :=
  ⟨⟨2434297618, 3439853568⟩, 19,
    [⟨⟨1709685019, 2415919104⟩, true, 28, 28⟩], 19⟩

theorem row13r515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2434297618 3439853568 :=
  path (face J) hinv route13r515 (by decide +kernel)

/-- Row (2,13), `t = 522 + 729z`: buyer `2467327762 + 3439853568z`. -/
def route13r522 : Chain :=
  ⟨⟨2467327762, 3439853568⟩, 19,
    [⟨⟨68536882, 95551488⟩, true, 17, 17⟩,
     ⟨⟨1949493682, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1732883284, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨3807604, 5308416⟩, false, 16, 16⟩,
     ⟨⟨216610354, 301989888⟩, false, 25, 25⟩,
     ⟨⟨548295058, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2467327762 3439853568 :=
  path (face J) hinv route13r522 (by decide +kernel)

/-- Row (2,13), `t = 567 + 729z`: buyer `2679664402 + 3439853568z`. -/
def route13r567 : Chain :=
  ⟨⟨2679664402, 3439853568⟩, 19,
    [⟨⟨74435122, 95551488⟩, true, 17, 17⟩,
     ⟨⟨396987355, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1882014139, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨595480978, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2679664402 3439853568 :=
  path (face J) hinv route13r567 (by decide +kernel)

/-- Row (2,13), `t = 576 + 729z`: buyer `2722131730 + 3439853568z`. -/
def route13r576 : Chain :=
  ⟨⟨2722131730, 3439853568⟩, 19,
    [⟨⟨75614770, 95551488⟩, true, 17, 17⟩,
     ⟨⟨226844308, 286654464⟩, false, 17, 17⟩,
     ⟨⟨119490004, 150994944⟩, true, 24, 24⟩,
     ⟨⟨179235028, 226492416⟩, false, 23, 23⟩,
     ⟨⟨604918162, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r576_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2722131730 3439853568 :=
  path (face J) hinv route13r576 (by decide +kernel)

/-- Row (2,13), `t = 633 + 729z`: buyer `2991091474 + 3439853568z`. -/
def route13r633 : Chain :=
  ⟨⟨2991091474, 3439853568⟩, 19,
    [⟨⟨2658747979, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨525184786, 603979776⟩, true, 26, 26⟩,
     ⟨⟨443124667, 509607936⟩, false, 21, 21⟩,
     ⟨⟨249257620, 286654464⟩, true, 17, 17⟩,
     ⟨⟨1575554356, 1811939328⟩, false, 26, 26⟩], 19⟩

theorem row13r633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2991091474 3439853568 :=
  path (face J) hinv route13r633 (by decide +kernel)

/-- Row (2,13), `t = 648 + 729z`: buyer `3061870354 + 3439853568z`. -/
def route13r648 : Chain :=
  ⟨⟨3061870354, 3439853568⟩, 19,
    [⟨⟨85051954, 95551488⟩, true, 17, 17⟩,
     ⟨⟨382733812, 429981696⟩, false, 16, 16⟩,
     ⟨⟨1075224754, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2721662740, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1075224340, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨680415634, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3061870354 3439853568 :=
  path (face J) hinv route13r648 (by decide +kernel)

/-- Row (2,13), `t = 657 + 729z`: buyer `3104337682 + 3439853568z`. -/
def route13r657 : Chain :=
  ⟨⟨3104337682, 3439853568⟩, 19,
    [⟨⟨2180275570, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨689852818, 764411904⟩, false, 20, 20⟩], 19⟩

theorem row13r657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3104337682 3439853568 :=
  path (face J) hinv route13r657 (by decide +kernel)

/-- Row (2,14), `t = 41 + 729z`: buyer `388787986 + 6879707136z`. -/
def route14r41 : Chain :=
  ⟨⟨388787986, 6879707136⟩, 20,
    [⟨⟨51198418, 905969664⟩, true, 25, 25⟩,
     ⟨⟨273058228, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r41_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 388787986 6879707136 :=
  path (face J) hinv route14r41 (by decide +kernel)

/-- Row (2,14), `t = 73 + 729z`: buyer `690777874 + 6879707136z`. -/
def route14r73 : Chain :=
  ⟨⟨690777874, 6879707136⟩, 20,
    [⟨⟨204674932, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨121288843, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨485155378, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r73_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 690777874 6879707136 :=
  path (face J) hinv route14r73 (by decide +kernel)

/-- Row (2,14), `t = 114 + 729z`: buyer `1077702418 + 6879707136z`. -/
def route14r114 : Chain :=
  ⟨⟨1077702418, 6879707136⟩, 20,
    [⟨⟨85247947, 544195584⟩, true, 10, 10⟩,
     ⟨⟨79829812, 509607936⟩, true, 21, 21⟩,
     ⟨⟨283839346, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨134712820, 859963392⟩, true, 17, 17⟩,
     ⟨⟨756904852, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1077702418 6879707136 :=
  path (face J) hinv route14r114 (by decide +kernel)

/-- Row (2,14), `t = 185 + 729z`: buyer `1747742482 + 6879707136z`. -/
def route14r185 : Chain :=
  ⟨⟨1747742482, 6879707136⟩, 20,
    [⟨⟨1227495403, 4831838208⟩, true, 29, 29⟩], 20⟩

theorem row14r185_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1747742482 6879707136 :=
  path (face J) hinv route14r185 (by decide +kernel)

/-- Row (2,14), `t = 294 + 729z`: buyer `2776395538 + 6879707136z`. -/
def route14r294 : Chain :=
  ⟨⟨2776395538, 6879707136⟩, 20,
    [⟨⟨1949951323, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2776395538 6879707136 :=
  path (face J) hinv route14r294 (by decide +kernel)

/-- Row (2,14), `t = 317 + 729z`: buyer `2993450770 + 6879707136z`. -/
def route14r317 : Chain :=
  ⟨⟨2993450770, 6879707136⟩, 20,
    [⟨⟨236786635, 544195584⟩, true, 10, 10⟩,
     ⟨⟨1330422571, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨140318002, 322486272⟩, false, 14, 14⟩,
     ⟨⟨262799506, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1051198075, 2415919104⟩, false, 28, 28⟩], 20⟩

theorem row14r317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2993450770 6879707136 :=
  path (face J) hinv route14r317 (by decide +kernel)

/-- Row (2,14), `t = 354 + 729z`: buyer `3342626578 + 6879707136z`. -/
def route14r354 : Chain :=
  ⟨⟨3342626578, 6879707136⟩, 20,
    [⟨⟨660271915, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1760724658, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨82533970, 169869312⟩, true, 21, 21⟩,
     ⟨⟨742805938, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨586908370, 1207959552⟩, false, 27, 27⟩], 20⟩

theorem row14r354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3342626578 6879707136 :=
  path (face J) hinv route14r354 (by decide +kernel)

/-- Row (2,14), `t = 390 + 729z`: buyer `3682365202 + 6879707136z`. -/
def route14r390 : Chain :=
  ⟨⟨3682365202, 6879707136⟩, 20,
    [⟨⟨2909523124, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1454761684, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1091071252, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨1293121387, 2415919104⟩, false, 28, 28⟩], 20⟩

theorem row14r390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3682365202 6879707136 :=
  path (face J) hinv route14r390 (by decide +kernel)

/-- Row (2,14), `t = 440 + 729z`: buyer `4154224402 + 6879707136z`. -/
def route14r440 : Chain :=
  ⟨⟨4154224402, 6879707136⟩, 20,
    [⟨⟨2917644571, 4831838208⟩, true, 29, 29⟩], 20⟩

theorem row14r440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4154224402 6879707136 :=
  path (face J) hinv route14r440 (by decide +kernel)

/-- Row (2,14), `t = 622 + 729z`: buyer `5871791890 + 6879707136z`. -/
def route14r622 : Chain :=
  ⟨⟨5871791890, 6879707136⟩, 20,
    [⟨⟨4123947115, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5871791890 6879707136 :=
  path (face J) hinv route14r622 (by decide +kernel)

/-- Row (2,14), `t = 624 + 729z`: buyer `5890666258 + 6879707136z`. -/
def route14r624 : Chain :=
  ⟨⟨5890666258, 6879707136⟩, 20,
    [⟨⟨4137203188, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨1309036978, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨72724267, 84934656⟩, true, 20, 20⟩,
     ⟨⟨1551451195, 1811939328⟩, false, 26, 26⟩], 20⟩

theorem row14r624_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5890666258 6879707136 :=
  path (face J) hinv route14r624 (by decide +kernel)

/-- Row (2,14), `t = 686 + 729z`: buyer `6475771666 + 6879707136z`. -/
def route14r686 : Chain :=
  ⟨⟨6475771666, 6879707136⟩, 20,
    [⟨⟨512243659, 544195584⟩, true, 10, 10⟩,
     ⟨⟨2878120747, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨284258836, 301989888⟩, true, 25, 25⟩,
     ⟨⟨2274070708, 2415919104⟩, false, 28, 28⟩], 20⟩

theorem row14r686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6475771666 6879707136 :=
  path (face J) hinv route14r686 (by decide +kernel)

/-- Row (2,14), `t = 695 + 729z`: buyer `6560706322 + 6879707136z`. -/
def route14r695 : Chain :=
  ⟨⟨6560706322, 6879707136⟩, 20,
    [⟨⟨647970994, 679477248⟩, true, 23, 23⟩,
     ⟨⟨4607793739, 4831838208⟩, false, 29, 29⟩], 20⟩

theorem row14r695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6560706322 6879707136 :=
  path (face J) hinv route14r695 (by decide +kernel)

/-- Row (2,15), `t = 72 + 729z`: buyer `1365536530 + 13759414272z`. -/
def route15r72 : Chain :=
  ⟨⟨1365536530, 13759414272⟩, 21,
    [⟨⟨108016075, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨170692075, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨682768306, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨239764987, 2415919104⟩, false, 28, 28⟩], 21⟩

theorem row15r72_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1365536530 13759414272 :=
  path (face J) hinv route15r72 (by decide +kernel)

/-- Row (2,15), `t = 165 + 729z`: buyer `3120852754 + 13759414272z`. -/
def route15r165 : Chain :=
  ⟨⟨3120852754, 13759414272⟩, 21,
    [⟨⟨308232370, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨2191874635, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3120852754 13759414272 :=
  path (face J) hinv route15r165 (by decide +kernel)

/-- Row (2,15), `t = 239 + 729z`: buyer `4517555986 + 13759414272z`. -/
def route15r239 : Chain :=
  ⟨⟨4517555986, 13759414272⟩, 21,
    [⟨⟨357345739, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨334633780, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1189809010, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨564694516, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3172823956, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4517555986 13759414272 :=
  path (face J) hinv route15r239 (by decide +kernel)

/-- Row (2,15), `t = 329 + 729z`: buyer `6216249106 + 13759414272z`. -/
def route15r329 : Chain :=
  ⟨⟨6216249106, 13759414272⟩, 21,
    [⟨⟨4365870427, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r329_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6216249106 13759414272 :=
  path (face J) hinv route15r329 (by decide +kernel)

/-- Row (2,15), `t = 359 + 729z`: buyer `6782480146 + 13759414272z`. -/
def route15r359 : Chain :=
  ⟨⟨6782480146, 13759414272⟩, 21,
    [⟨⟨1339749163, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨1507217842, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨1190888146, 2415919104⟩, false, 28, 28⟩], 21⟩

theorem row15r359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6782480146 13759414272 :=
  path (face J) hinv route15r359 (by decide +kernel)

/-- Row (2,15), `t = 377 + 729z`: buyer `7122218770 + 13759414272z`. -/
def route15r377 : Chain :=
  ⟨⟨7122218770, 13759414272⟩, 21,
    [⟨⟨563378635, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨890277355, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨3561109426, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨2501080939, 4831838208⟩, false, 29, 29⟩], 21⟩

theorem row15r377_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7122218770 13759414272 :=
  path (face J) hinv route15r377 (by decide +kernel)

/-- Row (2,15), `t = 402 + 729z`: buyer `7594077970 + 13759414272z`. -/
def route15r402 : Chain :=
  ⟨⟨7594077970, 13759414272⟩, 21,
    [⟨⟨5333563675, 9663676416⟩, true, 30, 30⟩], 21⟩

theorem row15r402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7594077970 13759414272 :=
  path (face J) hinv route15r402 (by decide +kernel)

/-- Row (2,15), `t = 441 + 729z`: buyer `8330178322 + 13759414272z`. -/
def route15r441 : Chain :=
  ⟨⟨8330178322, 13759414272⟩, 21,
    [⟨⟨658930123, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨1041272299, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨4165089202, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨3290934772, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨1462637620, 2415919104⟩, false, 28, 28⟩], 21⟩

theorem row15r441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8330178322 13759414272 :=
  path (face J) hinv route15r441 (by decide +kernel)

/-- Row (2,15), `t = 493 + 729z`: buyer `9311645458 + 13759414272z`. -/
def route15r493 : Chain :=
  ⟨⟨9311645458, 13759414272⟩, 21,
    [⟨⟨6539866219, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9311645458 13759414272 :=
  path (face J) hinv route15r493 (by decide +kernel)

/-- Row (2,15), `t = 525 + 729z`: buyer `9915625234 + 13759414272z`. -/
def route15r525 : Chain :=
  ⟨⟨9915625234, 13759414272⟩, 21,
    [⟨⟨784341451, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨4406944555, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨435253780, 603979776⟩, true, 26, 26⟩,
     ⟨⟨3482030260, 4831838208⟩, false, 29, 29⟩], 21⟩

theorem row15r525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9915625234 13759414272 :=
  path (face J) hinv route15r525 (by decide +kernel)

/-- Row (2,15), `t = 567 + 729z`: buyer `10708348690 + 13759414272z`. -/
def route15r567 : Chain :=
  ⟨⟨10708348690, 13759414272⟩, 21,
    [⟨⟨1410152914, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨7520815540, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r567_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10708348690 13759414272 :=
  path (face J) hinv route15r567 (by decide +kernel)

/-- Row (2,15), `t = 583 + 729z`: buyer `11010338578 + 13759414272z`. -/
def route15r583 : Chain :=
  ⟨⟨11010338578, 13759414272⟩, 21,
    [⟨⟨3262322548, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨4349763442, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨7732912690, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r583_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 11010338578 13759414272 :=
  path (face J) hinv route15r583 (by decide +kernel)

/-- Row (2,15), `t = 639 + 729z`: buyer `12067303186 + 13759414272z`. -/
def route15r639 : Chain :=
  ⟨⟨12067303186, 13759414272⟩, 21,
    [⟨⟨8475252715, 9663676416⟩, true, 30, 30⟩], 21⟩

theorem row15r639_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12067303186 13759414272 :=
  path (face J) hinv route15r639 (by decide +kernel)

/-- Row (2,15), `t = 705 + 729z`: buyer `13313011474 + 13759414272z`. -/
def route15r705 : Chain :=
  ⟨⟨13313011474, 13759414272⟩, 21,
    [⟨⟨1053080011, 1088391168⟩, true, 11, 11⟩,
     ⟨⟨1664126443, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨6656505778, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨4675076731, 4831838208⟩, false, 29, 29⟩], 21⟩

theorem row15r705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 13313011474 13759414272 :=
  path (face J) hinv route15r705 (by decide +kernel)

end CollatzConjecture.UnifiedTernary729Rows1315
