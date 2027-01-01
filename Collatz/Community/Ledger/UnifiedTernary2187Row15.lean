import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-2187 lines on row (2,15): 47 new classes

Formalizes the 47 new exact face-price Bottom-helper paths of
n-e5c486a484 on row (2,15) at `t = 30, 54, 131, 189, 234, 261, 276, 308, 357, 399, 435, 483, 546, 570, 677, 753, 778, 790, 800, 836, 869, 884, 897, 923, 947, 987, 1051, 1082, 1201, 1233, 1392, 1463, 1602, 1671, 1683, 1725, 1793, 1816, 1826, 1840, 1916, 1971, 1975, 2072, 2084, 2130, 2175 (mod 2187)`, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
47 whole ternary progressions only (each 1/2187 of the row
parameter, not lifts of the mod-729 classes, which are excluded):
no whole row is closed, neither callback is discharged, and
Collatz itself remains open. Unified Height-1 alone would not
prove Collatz; other Bottom floors remain. Binary overlap not
computed, no net coverage claimed. This completes the mod-2187 ternary scan of rows (2,7)-(2,15). -/

namespace CollatzConjecture.UnifiedTernary2187Row15
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,15), `t = 30 + 2187z`: buyer `572813074 + 41278242816z`. -/
def route15r30 : Chain :=
  ⟨⟨572813074, 41278242816⟩, 21,
    [⟨⟨18858043, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨536406571, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r30_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 572813074 41278242816 :=
  path (face J) hinv route15r30 (by decide +kernel)

/-- Row (2,15), `t = 54 + 2187z`: buyer `1025797906 + 41278242816z`. -/
def route15r54 : Chain :=
  ⟨⟨1025797906, 41278242816⟩, 21,
    [⟨⟨33771124, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨480300436, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r54_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1025797906 41278242816 :=
  path (face J) hinv route15r54 (by decide +kernel)

/-- Row (2,15), `t = 131 + 2187z`: buyer `2479124242 + 41278242816z`. -/
def route15r131 : Chain :=
  ⟨⟨2479124242, 41278242816⟩, 21,
    [⟨⟨196102603, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨183638836, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨2152018, 35831808⟩, false, 14, 14⟩,
     ⟨⟨81617266, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨2321557588, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r131_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2479124242 41278242816 :=
  path (face J) hinv route15r131 (by decide +kernel)

/-- Row (2,15), `t = 189 + 2187z`: buyer `3573837586 + 41278242816z`. -/
def route15r189 : Chain :=
  ⟨⟨3573837586, 41278242816⟩, 21,
    [⟨⟨1673346907, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 3573837586 41278242816 :=
  path (face J) hinv route15r189 (by decide +kernel)

/-- Row (2,15), `t = 234 + 2187z`: buyer `4423184146 + 41278242816z`. -/
def route15r234 : Chain :=
  ⟨⟨4423184146, 41278242816⟩, 21,
    [⟨⟨1553271796, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨517757266, 4831838208⟩, false, 29, 29⟩], 21⟩

theorem row15r234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4423184146 41278242816 :=
  path (face J) hinv route15r234 (by decide +kernel)

/-- Row (2,15), `t = 261 + 2187z`: buyer `4932792082 + 41278242816z`. -/
def route15r261 : Chain :=
  ⟨⟨4932792082, 41278242816⟩, 21,
    [⟨⟨974378683, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1154819179, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 4932792082 41278242816 :=
  path (face J) hinv route15r261 (by decide +kernel)

/-- Row (2,15), `t = 276 + 2187z`: buyer `5215907602 + 41278242816z`. -/
def route15r276 : Chain :=
  ⟨⟨5215907602, 41278242816⟩, 21,
    [⟨⟨2475518644, 19591041024⟩, false, 12, 12⟩,
     ⟨⟨3663298612, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨4884398155, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5215907602 41278242816 :=
  path (face J) hinv route15r276 (by decide +kernel)

/-- Row (2,15), `t = 308 + 2187z`: buyer `5819887378 + 41278242816z`. -/
def route15r308 : Chain :=
  ⟨⟨5819887378, 41278242816⟩, 21,
    [⟨⟨5449990555, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 5819887378 41278242816 :=
  path (face J) hinv route15r308 (by decide +kernel)

/-- Row (2,15), `t = 357 + 2187z`: buyer `6744731410 + 41278242816z`. -/
def route15r357 : Chain :=
  ⟨⟨6744731410, 41278242816⟩, 21,
    [⟨⟨3552780331, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨3158027083, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨789506740, 4831838208⟩, false, 29, 29⟩], 21⟩

theorem row15r357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 6744731410 41278242816 :=
  path (face J) hinv route15r357 (by decide +kernel)

/-- Row (2,15), `t = 399 + 2187z`: buyer `7537454866 + 41278242816z`. -/
def route15r399 : Chain :=
  ⟨⟨7537454866, 41278242816⟩, 21,
    [⟨⟨7058393947, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 7537454866 41278242816 :=
  path (face J) hinv route15r399 (by decide +kernel)

/-- Row (2,15), `t = 435 + 2187z`: buyer `8216932114 + 41278242816z`. -/
def route15r435 : Chain :=
  ⟨⟨8216932114, 41278242816⟩, 21,
    [⟨⟨3246195403, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3847342699, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 8216932114 41278242816 :=
  path (face J) hinv route15r435 (by decide +kernel)

/-- Row (2,15), `t = 483 + 2187z`: buyer `9122901778 + 41278242816z`. -/
def route15r483 : Chain :=
  ⟨⟨9122901778, 41278242816⟩, 21,
    [⟨⟨7697448370, 34828517376⟩, false, 16, 16⟩,
     ⟨⟨1201369780, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨2135768500, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 9122901778 41278242816 :=
  path (face J) hinv route15r483 (by decide +kernel)

/-- Row (2,15), `t = 546 + 2187z`: buyer `10311986962 + 41278242816z`. -/
def route15r546 : Chain :=
  ⟨⟨10311986962, 41278242816⟩, 21,
    [⟨⟨2715914260, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4828292020, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10311986962 41278242816 :=
  path (face J) hinv route15r546 (by decide +kernel)

/-- Row (2,15), `t = 570 + 2187z`: buyer `10764971794 + 41278242816z`. -/
def route15r570 : Chain :=
  ⟨⟨10764971794, 41278242816⟩, 21,
    [⟨⟨1063207090, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨5040389170, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 10764971794 41278242816 :=
  path (face J) hinv route15r570 (by decide +kernel)

/-- Row (2,15), `t = 677 + 2187z`: buyer `12784529170 + 41278242816z`. -/
def route15r677 : Chain :=
  ⟨⟨12784529170, 41278242816⟩, 21,
    [⟨⟨8978983444, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨315667387, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨11971977931, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12784529170 41278242816 :=
  path (face J) hinv route15r677 (by decide +kernel)

/-- Row (2,15), `t = 753 + 2187z`: buyer `14218981138 + 41278242816z`. -/
def route15r753 : Chain :=
  ⟨⟨14218981138, 41278242816⟩, 21,
    [⟨⟨1124743627, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨1777372651, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨7109490610, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3328814971, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14218981138 41278242816 :=
  path (face J) hinv route15r753 (by decide +kernel)

/-- Row (2,15), `t = 778 + 2187z`: buyer `14690840338 + 41278242816z`. -/
def route15r778 : Chain :=
  ⟨⟨14690840338, 41278242816⟩, 21,
    [⟨⟨13058524747, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨3869192539, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨1836355060, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨13757128948, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14690840338 41278242816 :=
  path (face J) hinv route15r778 (by decide +kernel)

/-- Row (2,15), `t = 790 + 2187z`: buyer `14917332754 + 41278242816z`. -/
def route15r790 : Chain :=
  ⟨⟨14917332754, 41278242816⟩, 21,
    [⟨⟨3492306523, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13969226098, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 14917332754 41278242816 :=
  path (face J) hinv route15r790 (by decide +kernel)

/-- Row (2,15), `t = 800 + 2187z`: buyer `15106076434 + 41278242816z`. -/
def route15r800 : Chain :=
  ⟨⟨15106076434, 41278242816⟩, 21,
    [⟨⟨1194914251, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨2652370075, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨8951749003, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨14145973723, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r800_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15106076434 41278242816 :=
  path (face J) hinv route15r800 (by decide +kernel)

/-- Row (2,15), `t = 836 + 2187z`: buyer `15785553682 + 41278242816z`. -/
def route15r836 : Chain :=
  ⟨⟨15785553682, 41278242816⟩, 21,
    [⟨⟨4157512075, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨3507900850, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨7391132587, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 15785553682 41278242816 :=
  path (face J) hinv route15r836 (by decide +kernel)

/-- Row (2,15), `t = 869 + 2187z`: buyer `16408407826 + 41278242816z`. -/
def route15r869 : Chain :=
  ⟨⟨16408407826, 41278242816⟩, 21,
    [⟨⟨1297930699, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨2051050987, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨11524149307, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2051050996, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨15365532340, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r869_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16408407826 41278242816 :=
  path (face J) hinv route15r869 (by decide +kernel)

/-- Row (2,15), `t = 884 + 2187z`: buyer `16691523346 + 41278242816z`. -/
def route15r884 : Chain :=
  ⟨⟨16691523346, 41278242816⟩, 21,
    [⟨⟨1320325579, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨2086440427, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8345761714, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨1953831700, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨3907663444, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r884_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16691523346 41278242816 :=
  path (face J) hinv route15r884 (by decide +kernel)

/-- Row (2,15), `t = 897 + 2187z`: buyer `16936890130 + 41278242816z`. -/
def route15r897 : Chain :=
  ⟨⟨16936890130, 41278242816⟩, 21,
    [⟨⟨1339734475, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨2117111275, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8468445106, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨3345558571, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨1982553211, 4831838208⟩, false, 29, 29⟩], 21⟩

theorem row15r897_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 16936890130 41278242816 :=
  path (face J) hinv route15r897 (by decide +kernel)

/-- Row (2,15), `t = 923 + 2187z`: buyer `17427623698 + 41278242816z`. -/
def route15r923 : Chain :=
  ⟨⟨17427623698, 41278242816⟩, 21,
    [⟨⟨16319969515, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17427623698 41278242816 :=
  path (face J) hinv route15r923 (by decide +kernel)

/-- Row (2,15), `t = 947 + 2187z`: buyer `17880608530 + 41278242816z`. -/
def route15r947 : Chain :=
  ⟨⟨17880608530, 41278242816⟩, 21,
    [⟨⟨1414384075, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨2235076075, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨7063944139, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨16744163860, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨8372081908, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r947_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 17880608530 41278242816 :=
  path (face J) hinv route15r947 (by decide +kernel)

/-- Row (2,15), `t = 987 + 2187z`: buyer `18635583250 + 41278242816z`. -/
def route15r987 : Chain :=
  ⟨⟨18635583250, 41278242816⟩, 21,
    [⟨⟨1474103755, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨2329447915, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨9317791666, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨17451154315, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 18635583250 41278242816 :=
  path (face J) hinv route15r987 (by decide +kernel)

/-- Row (2,15), `t = 1051 + 2187z`: buyer `19843542802 + 41278242816z`. -/
def route15r1051 : Chain :=
  ⟨⟨19843542802, 41278242816⟩, 21,
    [⟨⟨18582339115, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5879568331, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨18582339124, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 19843542802 41278242816 :=
  path (face J) hinv route15r1051 (by decide +kernel)

/-- Row (2,15), `t = 1082 + 2187z`: buyer `20428648210 + 41278242816z`. -/
def route15r1082 : Chain :=
  ⟨⟨20428648210, 41278242816⟩, 21,
    [⟨⟨2391282091, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨4539699595, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨8618336020, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨9565128379, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r1082_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 20428648210 41278242816 :=
  path (face J) hinv route15r1082 (by decide +kernel)

/-- Row (2,15), `t = 1201 + 2187z`: buyer `22674698002 + 41278242816z`. -/
def route15r1201 : Chain :=
  ⟨⟨22674698002, 41278242816⟩, 21,
    [⟨⟨20155287115, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨21233553499, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r1201_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22674698002 41278242816 :=
  path (face J) hinv route15r1201 (by decide +kernel)

/-- Row (2,15), `t = 1233 + 2187z`: buyer `23278677778 + 41278242816z`. -/
def route15r1233 : Chain :=
  ⟨⟨23278677778, 41278242816⟩, 21,
    [⟨⟨21799145899, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r1233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 23278677778 41278242816 :=
  path (face J) hinv route15r1233 (by decide +kernel)

/-- Row (2,15), `t = 1392 + 2187z`: buyer `26279702290 + 41278242816z`. -/
def route15r1392 : Chain :=
  ⟨⟨26279702290, 41278242816⟩, 21,
    [⟨⟨12304716571, 19327352832⟩, true, 31, 31⟩], 21⟩

theorem row15r1392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26279702290 41278242816 :=
  path (face J) hinv route15r1392 (by decide +kernel)

/-- Row (2,15), `t = 1463 + 2187z`: buyer `27619782418 + 41278242816z`. -/
def route15r1463 : Chain :=
  ⟨⟨27619782418, 41278242816⟩, 21,
    [⟨⟨2184767947, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨12932170651, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7274345995, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨12932170642, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r1463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 27619782418 41278242816 :=
  path (face J) hinv route15r1463 (by decide +kernel)

/-- Row (2,15), `t = 1602 + 2187z`: buyer `30243319570 + 41278242816z`. -/
def route15r1602 : Chain :=
  ⟨⟨30243319570, 41278242816⟩, 21,
    [⟨⟨2392293835, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨3780414955, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨15121659826, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨28321133275, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r1602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30243319570 41278242816 :=
  path (face J) hinv route15r1602 (by decide +kernel)

/-- Row (2,15), `t = 1671 + 2187z`: buyer `31545650962 + 41278242816z`. -/
def route15r1671 : Chain :=
  ⟨⟨31545650962, 41278242816⟩, 21,
    [⟨⟨5538879730, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨29540691892, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31545650962 41278242816 :=
  path (face J) hinv route15r1671 (by decide +kernel)

/-- Row (2,15), `t = 1683 + 2187z`: buyer `31772143378 + 41278242816z`. -/
def route15r1683 : Chain :=
  ⟨⟨31772143378, 41278242816⟩, 21,
    [⟨⟨2513226187, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨3971517931, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨15886071730, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨29752789042, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1683_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 31772143378 41278242816 :=
  path (face J) hinv route15r1683 (by decide +kernel)

/-- Row (2,15), `t = 1725 + 2187z`: buyer `32564866834 + 41278242816z`. -/
def route15r1725 : Chain :=
  ⟨⟨32564866834, 41278242816⟩, 21,
    [⟨⟨30495129067, 38654705664⟩, true, 32, 32⟩], 21⟩

theorem row15r1725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 32564866834 41278242816 :=
  path (face J) hinv route15r1725 (by decide +kernel)

/-- Row (2,15), `t = 1793 + 2187z`: buyer `33848323858 + 41278242816z`. -/
def route15r1793 : Chain :=
  ⟨⟨33848323858, 41278242816⟩, 21,
    [⟨⟨3343044331, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨15848506459, 19327352832⟩, true, 31, 31⟩], 21⟩

theorem row15r1793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 33848323858 41278242816 :=
  path (face J) hinv route15r1793 (by decide +kernel)

/-- Row (2,15), `t = 1816 + 2187z`: buyer `34282434322 + 41278242816z`. -/
def route15r1816 : Chain :=
  ⟨⟨34282434322, 41278242816⟩, 21,
    [⟨⟨32103532459, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34282434322 41278242816 :=
  path (face J) hinv route15r1816 (by decide +kernel)

/-- Row (2,15), `t = 1826 + 2187z`: buyer `34471178002 + 41278242816z`. -/
def route15r1826 : Chain :=
  ⟨⟨34471178002, 41278242816⟩, 21,
    [⟨⟨2726724043, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨4308897259, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨1513138132, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨119691595, 143327232⟩, true, 16, 16⟩,
     ⟨⟨32280280084, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1826_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34471178002 41278242816 :=
  path (face J) hinv route15r1826 (by decide +kernel)

/-- Row (2,15), `t = 1840 + 2187z`: buyer `34735419154 + 41278242816z`. -/
def route15r1840 : Chain :=
  ⟨⟨34735419154, 41278242816⟩, 21,
    [⟨⟨30875928139, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨23824018, 28311552⟩, true, 20, 20⟩,
     ⟨⟨16263863380, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r1840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 34735419154 41278242816 :=
  path (face J) hinv route15r1840 (by decide +kernel)

/-- Row (2,15), `t = 1916 + 2187z`: buyer `36169871122 + 41278242816z`. -/
def route15r1916 : Chain :=
  ⟨⟨36169871122, 41278242816⟩, 21,
    [⟨⟨2861093323, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨4521233899, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨21433997746, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨4521233908, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨8467752178, 9663676416⟩, false, 30, 30⟩], 21⟩

theorem row15r1916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 36169871122 41278242816 :=
  path (face J) hinv route15r1916 (by decide +kernel)

/-- Row (2,15), `t = 1971 + 2187z`: buyer `37207961362 + 41278242816z`. -/
def route15r1971 : Chain :=
  ⟨⟨37207961362, 41278242816⟩, 21,
    [⟨⟨5512290571, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨15697108756, 17414258688⟩, false, 15, 15⟩,
     ⟨⟨6533085115, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨34843120651, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r1971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37207961362 41278242816 :=
  path (face J) hinv route15r1971 (by decide +kernel)

/-- Row (2,15), `t = 1975 + 2187z`: buyer `37283458834 + 41278242816z`. -/
def route15r1975 : Chain :=
  ⟨⟨37283458834, 41278242816⟩, 21,
    [⟨⟨17456909851, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r1975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 37283458834 41278242816 :=
  path (face J) hinv route15r1975 (by decide +kernel)

/-- Row (2,15), `t = 2072 + 2187z`: buyer `39114272530 + 41278242816z`. -/
def route15r2072 : Chain :=
  ⟨⟨39114272530, 41278242816⟩, 21,
    [⟨⟨3094000075, 3265173504⟩, true, 11, 11⟩,
     ⟨⟨4889284075, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨19557136306, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨9157067947, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨36628271668, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r2072_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39114272530 41278242816 :=
  path (face J) hinv route15r2072 (by decide +kernel)

/-- Row (2,15), `t = 2084 + 2187z`: buyer `39340764946 + 41278242816z`. -/
def route15r2084 : Chain :=
  ⟨⟨39340764946, 41278242816⟩, 21,
    [⟨⟨9210092203, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11064590164, 11609505792⟩, false, 16, 16⟩,
     ⟨⟨4371196114, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨4917595636, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨36840368818, 38654705664⟩, false, 32, 32⟩], 21⟩

theorem row15r2084_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 39340764946 41278242816 :=
  path (face J) hinv route15r2084 (by decide +kernel)

/-- Row (2,15), `t = 2130 + 2187z`: buyer `40208985874 + 41278242816z`. -/
def route15r2130 : Chain :=
  ⟨⟨40208985874, 41278242816⟩, 21,
    [⟨⟨21180041938, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨1765003483, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨18826703947, 19327352832⟩, false, 31, 31⟩], 21⟩

theorem row15r2130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 40208985874 41278242816 :=
  path (face J) hinv route15r2130 (by decide +kernel)

/-- Row (2,15), `t = 2175 + 2187z`: buyer `41058332434 + 41278242816z`. -/
def route15r2175 : Chain :=
  ⟨⟨41058332434, 41278242816⟩, 21,
    [⟨⟨9612193051, 9663676416⟩, true, 30, 30⟩], 21⟩

theorem row15r2175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 41058332434 41278242816 :=
  path (face J) hinv route15r2175 (by decide +kernel)

end CollatzConjecture.UnifiedTernary2187Row15
