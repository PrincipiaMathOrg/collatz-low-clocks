import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-19683 lines on rows (2,7)-(2,8): 7+70 new classes

Formalizes the 7+70 new exact face-price Bottom-helper paths of
n-c6cde7c98d on rows (2,7) and (2,8) (t lists in note.md, mod
19683), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 77 whole ternary progressions only (each 1/19683
of its row parameter, not lifts of the 12+54 mod-6561 classes,
whose 36+162 lifts are excluded; row-8 parents 2925 and 4278
mod 6561 have all three lifts paid by separate certificates, no
mod-6561 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary19683Rows78
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,7), `t = 2802 + 19683z`: buyer `206642962 + 1451188224z`. -/
def route7r2802 : Chain :=
  ⟨⟨206642962, 1451188224⟩, 13,
    [⟨⟨122455090, 859963392⟩, true, 17, 17⟩,
     ⟨⟨96754699, 679477248⟩, true, 23, 23⟩,
     ⟨⟨377947, 2654208⟩, false, 15, 15⟩,
     ⟨⟨172008244, 1207959552⟩, false, 27, 27⟩], 13⟩

theorem row7r2802_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206642962 1451188224 :=
  path (face J) hinv route7r2802 (by decide +kernel)

/-- Row (2,7), `t = 4557 + 19683z`: buyer `336035602 + 1451188224z`. -/
def route7r4557 : Chain :=
  ⟨⟨336035602, 1451188224⟩, 13,
    [⟨⟨199132210, 859963392⟩, true, 17, 17⟩,
     ⟨⟨44251570, 191102976⟩, false, 18, 18⟩,
     ⟨⟨34964146, 150994944⟩, true, 24, 24⟩,
     ⟨⟨49783060, 214990848⟩, false, 15, 15⟩,
     ⟨⟨139856914, 603979776⟩, false, 26, 26⟩], 13⟩

theorem row7r4557_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 336035602 1451188224 :=
  path (face J) hinv route7r4557 (by decide +kernel)

/-- Row (2,7), `t = 8559 + 19683z`: buyer `631095058 + 1451188224z`. -/
def route7r8559 : Chain :=
  ⟨⟨631095058, 1451188224⟩, 13,
    [⟨⟨221619115, 509607936⟩, true, 21, 21⟩,
     ⟨⟨262659691, 603979776⟩, false, 26, 26⟩], 13⟩

theorem row7r8559_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 631095058 1451188224 :=
  path (face J) hinv route7r8559 (by decide +kernel)

/-- Row (2,7), `t = 10661 + 19683z`: buyer `786071314 + 1451188224z`. -/
def route7r10661 : Chain :=
  ⟨⟨786071314, 1451188224⟩, 13,
    [⟨⟨81790075, 150994944⟩, true, 24, 24⟩,
     ⟨⟨6469723, 11943936⟩, true, 14, 14⟩,
     ⟨⟨736110676, 1358954496⟩, false, 24, 24⟩], 13⟩

theorem row7r10661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 786071314 1451188224 :=
  path (face J) hinv route7r10661 (by decide +kernel)

/-- Row (2,7), `t = 12900 + 19683z`: buyer `951148306 + 1451188224z`. -/
def route7r12900 : Chain :=
  ⟨⟨951148306, 1451188224⟩, 13,
    [⟨⟨563643442, 859963392⟩, true, 17, 17⟩,
     ⟨⟨197932402, 301989888⟩, true, 25, 25⟩,
     ⟨⟨593797204, 905969664⟩, false, 25, 25⟩], 13⟩

theorem row7r12900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 951148306 1451188224 :=
  path (face J) hinv route7r12900 (by decide +kernel)

/-- Row (2,7), `t = 13413 + 19683z`: buyer `988970770 + 1451188224z`. -/
def route7r13413 : Chain :=
  ⟨⟨988970770, 1451188224⟩, 13,
    [⟨⟨130234834, 191102976⟩, true, 18, 18⟩,
     ⟨⟨146514196, 214990848⟩, true, 15, 15⟩,
     ⟨⟨411606388, 603979776⟩, false, 26, 26⟩], 13⟩

theorem row7r13413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 988970770 1451188224 :=
  path (face J) hinv route7r13413 (by decide +kernel)

/-- Row (2,7), `t = 13447 + 19683z`: buyer `991477522 + 1451188224z`. -/
def route7r13447 : Chain :=
  ⟨⟨991477522, 1451188224⟩, 13,
    [⟨⟨154743634, 226492416⟩, true, 23, 23⟩,
     ⟨⟨825299380, 1207959552⟩, false, 27, 27⟩], 13⟩

theorem row7r13447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 991477522 1451188224 :=
  path (face J) hinv route7r13447 (by decide +kernel)

/-- Row (2,8), `t = 242 + 19683z`: buyer `35704594 + 2902376448z`. -/
def route8r242 : Chain :=
  ⟨⟨35704594, 2902376448⟩, 14,
    [⟨⟨7430068, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1393138, 113246208⟩, false, 22, 22⟩,
     ⟨⟨18807355, 1528823808⟩, false, 21, 21⟩], 14⟩

theorem row8r242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 35704594 2902376448 :=
  path (face J) hinv route8r242 (by decide +kernel)

/-- Row (2,8), `t = 384 + 19683z`: buyer `56643346 + 2902376448z`. -/
def route8r384 : Chain :=
  ⟨⟨56643346, 2902376448⟩, 14,
    [⟨⟨35362162, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨393355, 20155392⟩, false, 10, 10⟩,
     ⟨⟨2946772, 150994944⟩, true, 24, 24⟩,
     ⟨⟨13260916, 679477248⟩, false, 23, 23⟩,
     ⟨⟨23574772, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 56643346 2902376448 :=
  path (face J) hinv route8r384 (by decide +kernel)

/-- Row (2,8), `t = 410 + 19683z`: buyer `60477202 + 2902376448z`. -/
def route8r410 : Chain :=
  ⟨⟨60477202, 2902376448⟩, 14,
    [⟨⟨6292603, 301989888⟩, true, 25, 25⟩,
     ⟨⟨497755, 23887872⟩, true, 15, 15⟩,
     ⟨⟨56633428, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 60477202 2902376448 :=
  path (face J) hinv route8r410 (by decide +kernel)

/-- Row (2,8), `t = 421 + 19683z`: buyer `62099218 + 2902376448z`. -/
def route8r421 : Chain :=
  ⟨⟨62099218, 2902376448⟩, 14,
    [⟨⟨32710699, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨25845490, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 62099218 2902376448 :=
  path (face J) hinv route8r421 (by decide +kernel)

/-- Row (2,8), `t = 815 + 19683z`: buyer `120196882 + 2902376448z`. -/
def route8r815 : Chain :=
  ⟨⟨120196882, 2902376448⟩, 14,
    [⟨⟨50025547, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨879355, 21233664⟩, false, 18, 18⟩,
     ⟨⟨56278738, 1358954496⟩, false, 24, 24⟩], 14⟩

theorem row8r815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120196882 2902376448 :=
  path (face J) hinv route8r815 (by decide +kernel)

/-- Row (2,8), `t = 870 + 19683z`: buyer `128306962 + 2902376448z`. -/
def route8r870 : Chain :=
  ⟨⟨128306962, 2902376448⟩, 14,
    [⟨⟨120152107, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨106801867, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r870_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128306962 2902376448 :=
  path (face J) hinv route8r870 (by decide +kernel)

/-- Row (2,8), `t = 1708 + 19683z`: buyer `251875090 + 2902376448z`. -/
def route8r1708 : Chain :=
  ⟨⟨251875090, 2902376448⟩, 14,
    [⟨⟨58966642, 679477248⟩, true, 23, 23⟩,
     ⟨⟨52414795, 603979776⟩, true, 26, 26⟩,
     ⟨⟨39311092, 452984832⟩, false, 24, 24⟩,
     ⟨⟨199012411, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r1708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 251875090 2902376448 :=
  path (face J) hinv route8r1708 (by decide +kernel)

/-- Row (2,8), `t = 1786 + 19683z`: buyer `263376658 + 2902376448z`. -/
def route8r1786 : Chain :=
  ⟨⟨263376658, 2902376448⟩, 14,
    [⟨⟨34683346, 382205952⟩, true, 19, 19⟩,
     ⟨⟨39018772, 429981696⟩, true, 16, 16⟩,
     ⟨⟨109616500, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r1786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 263376658 2902376448 :=
  path (face J) hinv route8r1786 (by decide +kernel)

/-- Row (2,8), `t = 1803 + 19683z`: buyer `265883410 + 2902376448z`. -/
def route8r1803 : Chain :=
  ⟨⟨265883410, 2902376448⟩, 14,
    [⟨⟨41497426, 452984832⟩, true, 24, 24⟩,
     ⟨⟨221319604, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r1803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 265883410 2902376448 :=
  path (face J) hinv route8r1803 (by decide +kernel)

/-- Row (2,8), `t = 1857 + 19683z`: buyer `273846034 + 2902376448z`. -/
def route8r1857 : Chain :=
  ⟨⟨273846034, 2902376448⟩, 14,
    [⟨⟨243418699, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨48082708, 509607936⟩, true, 21, 21⟩,
     ⟨⟨9015508, 95551488⟩, false, 17, 17⟩,
     ⟨⟨227947636, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r1857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 273846034 2902376448 :=
  path (face J) hinv route8r1857 (by decide +kernel)

/-- Row (2,8), `t = 1908 + 19683z`: buyer `281366290 + 2902376448z`. -/
def route8r1908 : Chain :=
  ⟨⟨281366290, 2902376448⟩, 14,
    [⟨⟨234207451, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨98806267, 1019215872⟩, false, 22, 22⟩], 14⟩

theorem row8r1908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 281366290 2902376448 :=
  path (face J) hinv route8r1908 (by decide +kernel)

/-- Row (2,8), `t = 2925 + 19683z`: buyer `431329042 + 2902376448z`. -/
def route8r2925 : Chain :=
  ⟨⟨431329042, 2902376448⟩, 14,
    [⟨⟨50489362, 339738624⟩, true, 22, 22⟩,
     ⟨⟨3993787, 26873856⟩, false, 12, 12⟩,
     ⟨⟨359035435, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨151468084, 1019215872⟩, false, 22, 22⟩], 14⟩

theorem row8r2925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 431329042 2902376448 :=
  path (face J) hinv route8r2925 (by decide +kernel)

/-- Row (2,8), `t = 2973 + 19683z`: buyer `438406930 + 2902376448z`. -/
def route8r2973 : Chain :=
  ⟨⟨438406930, 2902376448⟩, 14,
    [⟨⟨389695051, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨36533908, 241864704⟩, false, 12, 12⟩,
     ⟨⟨182463508, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨273695284, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r2973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 438406930 2902376448 :=
  path (face J) hinv route8r2973 (by decide +kernel)

/-- Row (2,8), `t = 3387 + 19683z`: buyer `499453714 + 2902376448z`. -/
def route8r3387 : Chain :=
  ⟨⟨499453714, 2902376448⟩, 14,
    [⟨⟨98657524, 573308928⟩, true, 18, 18⟩,
     ⟨⟨207870994, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r3387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 499453714 2902376448 :=
  path (face J) hinv route8r3387 (by decide +kernel)

/-- Row (2,8), `t = 3782 + 19683z`: buyer `557698834 + 2902376448z`. -/
def route8r3782 : Chain :=
  ⟨⟨557698834, 2902376448⟩, 14,
    [⟨⟨522252955, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨293767282, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨464224843, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r3782_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 557698834 2902376448 :=
  path (face J) hinv route8r3782 (by decide +kernel)

/-- Row (2,8), `t = 4278 + 19683z`: buyer `630837010 + 2902376448z`. -/
def route8r4278 : Chain :=
  ⟨⟨630837010, 2902376448⟩, 14,
    [⟨⟨124609780, 573308928⟩, true, 18, 18⟩,
     ⟨⟨52569748, 241864704⟩, false, 12, 12⟩,
     ⟨⟨262552276, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨393828436, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r4278_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 630837010 2902376448 :=
  path (face J) hinv route8r4278 (by decide +kernel)

/-- Row (2,8), `t = 4534 + 19683z`: buyer `668585746 + 2902376448z`. -/
def route8r4534 : Chain :=
  ⟨⟨668585746, 2902376448⟩, 14,
    [⟨⟨556526386, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨66033163, 286654464⟩, true, 17, 17⟩,
     ⟨⟨352176850, 1528823808⟩, false, 21, 21⟩], 14⟩

theorem row8r4534_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 668585746 2902376448 :=
  path (face J) hinv route8r4534 (by decide +kernel)

/-- Row (2,8), `t = 4580 + 19683z`: buyer `675368722 + 2902376448z`. -/
def route8r4580 : Chain :=
  ⟨⟨675368722, 2902376448⟩, 14,
    [⟨⟨562172491, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨421629364, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r4580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 675368722 2902376448 :=
  path (face J) hinv route8r4580 (by decide +kernel)

/-- Row (2,8), `t = 4903 + 19683z`: buyer `722997010 + 2902376448z`. -/
def route8r4903 : Chain :=
  ⟨⟨722997010, 2902376448⟩, 14,
    [⟨⟨253891954, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨300908980, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨610028722, 2448880128⟩, true, 9, 9⟩], 14⟩

theorem row8r4903_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 722997010 2902376448 :=
  path (face J) hinv route8r4903 (by decide +kernel)

/-- Row (2,8), `t = 5005 + 19683z`: buyer `738037522 + 2902376448z`. -/
def route8r5005 : Chain :=
  ⟨⟨738037522, 2902376448⟩, 14,
    [⟨⟨307168795, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨583140754, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r5005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 738037522 2902376448 :=
  path (face J) hinv route8r5005 (by decide +kernel)

/-- Row (2,8), `t = 5248 + 19683z`: buyer `773869330 + 2902376448z`. -/
def route8r5248 : Chain :=
  ⟨⟨773869330, 2902376448⟩, 14,
    [⟨⟨322081876, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨80520562, 301989888⟩, true, 25, 25⟩,
     ⟨⟨80520436, 301989888⟩, false, 25, 25⟩,
     ⟨⟨362341963, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨611452306, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r5248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 773869330 2902376448 :=
  path (face J) hinv route8r5248 (by decide +kernel)

/-- Row (2,8), `t = 5799 + 19683z`: buyer `855117586 + 2902376448z`. -/
def route8r5799 : Chain :=
  ⟨⟨855117586, 2902376448⟩, 14,
    [⟨⟨760104523, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨355897108, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨100096084, 339738624⟩, false, 22, 22⟩,
     ⟨⟨11876635, 40310784⟩, true, 11, 11⟩,
     ⟨⟨711794260, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r5799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 855117586 2902376448 :=
  path (face J) hinv route8r5799 (by decide +kernel)

/-- Row (2,8), `t = 5966 + 19683z`: buyer `879742738 + 2902376448z`. -/
def route8r5966 : Chain :=
  ⟨⟨879742738, 2902376448⟩, 14,
    [⟨⟨274609531, 905969664⟩, true, 25, 25⟩,
     ⟨⟨732292075, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r5966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 879742738 2902376448 :=
  path (face J) hinv route8r5966 (by decide +kernel)

/-- Row (2,8), `t = 6271 + 19683z`: buyer `924716818 + 2902376448z`. -/
def route8r6271 : Chain :=
  ⟨⟨924716818, 2902376448⟩, 14,
    [⟨⟨865944235, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨36081010, 113246208⟩, true, 22, 22⟩,
     ⟨⟨192432052, 603979776⟩, false, 26, 26⟩], 14⟩

theorem row8r6271_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 924716818 2902376448 :=
  path (face J) hinv route8r6271 (by decide +kernel)

/-- Row (2,8), `t = 6721 + 19683z`: buyer `991072018 + 2902376448z`. -/
def route8r6721 : Chain :=
  ⟨⟨991072018, 2902376448⟩, 14,
    [⟨⟨824961844, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨9667531, 28311552⟩, true, 20, 20⟩,
     ⟨⟨191179, 559872⟩, false, 8, 8⟩,
     ⟨⟨8156971, 23887872⟩, false, 15, 15⟩,
     ⟨⟨522046162, 1528823808⟩, false, 21, 21⟩], 14⟩

theorem row8r6721_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 991072018 2902376448 :=
  path (face J) hinv route8r6721 (by decide +kernel)

/-- Row (2,8), `t = 7216 + 19683z`: buyer `1064062738 + 2902376448z`. -/
def route8r7216 : Chain :=
  ⟨⟨1064062738, 2902376448⟩, 14,
    [⟨⟨442859419, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨442859284, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨186831316, 509607936⟩, false, 21, 21⟩,
     ⟨⟨840740923, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r7216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1064062738 2902376448 :=
  path (face J) hinv route8r7216 (by decide +kernel)

/-- Row (2,8), `t = 7295 + 19683z`: buyer `1075711762 + 2902376448z`. -/
def route8r7295 : Chain :=
  ⟨⟨1075711762, 2902376448⟩, 14,
    [⟨⟨895415410, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨755506747, 2038431744⟩, false, 23, 23⟩], 14⟩

theorem row8r7295_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1075711762 2902376448 :=
  path (face J) hinv route8r7295 (by decide +kernel)

/-- Row (2,8), `t = 7794 + 19683z`: buyer `1149292306 + 2902376448z`. -/
def route8r7794 : Chain :=
  ⟨⟨1149292306, 2902376448⟩, 14,
    [⟨⟨956663371, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨717497524, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r7794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1149292306 2902376448 :=
  path (face J) hinv route8r7794 (by decide +kernel)

/-- Row (2,8), `t = 7815 + 19683z`: buyer `1152388882 + 2902376448z`. -/
def route8r7815 : Chain :=
  ⟨⟨1152388882, 2902376448⟩, 14,
    [⟨⟨719430706, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨18969364, 47775744⟩, true, 16, 16⟩,
     ⟨⟨479620468, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r7815_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1152388882 2902376448 :=
  path (face J) hinv route8r7815 (by decide +kernel)

/-- Row (2,8), `t = 8117 + 19683z`: buyer `1196920594 + 2902376448z`. -/
def route8r8117 : Chain :=
  ⟨⟨1196920594, 2902376448⟩, 14,
    [⟨⟨747231634, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨93403954, 226492416⟩, true, 23, 23⟩,
     ⟨⟨498154420, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r8117_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1196920594 2902376448 :=
  path (face J) hinv route8r8117 (by decide +kernel)

/-- Row (2,8), `t = 8626 + 19683z`: buyer `1271975698 + 2902376448z`. -/
def route8r8626 : Chain :=
  ⟨⟨1271975698, 2902376448⟩, 14,
    [⟨⟨251254459, 573308928⟩, true, 18, 18⟩,
     ⟨⟨297783019, 679477248⟩, false, 23, 23⟩,
     ⟨⟨66174004, 150994944⟩, true, 24, 24⟩,
     ⟨⟨1191132244, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r8626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1271975698 2902376448 :=
  path (face J) hinv route8r8626 (by decide +kernel)

/-- Row (2,8), `t = 9422 + 19683z`: buyer `1389350674 + 2902376448z`. -/
def route8r9422 : Chain :=
  ⟨⟨1389350674, 2902376448⟩, 14,
    [⟨⟨487892692, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨867364786, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨578243188, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r9422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1389350674 2902376448 :=
  path (face J) hinv route8r9422 (by decide +kernel)

/-- Row (2,8), `t = 9486 + 19683z`: buyer `1398787858 + 2902376448z`. -/
def route8r9486 : Chain :=
  ⟨⟨1398787858, 2902376448⟩, 14,
    [⟨⟨163735570, 339738624⟩, true, 22, 22⟩,
     ⟨⟨368404948, 764411904⟩, false, 20, 20⟩,
     ⟨⟨414455563, 859963392⟩, false, 17, 17⟩,
     ⟨⟨72771346, 150994944⟩, true, 24, 24⟩,
     ⟨⟨155420884, 322486272⟩, false, 14, 14⟩,
     ⟨⟨1164341908, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨233131339, 483729408⟩, false, 13, 13⟩,
     ⟨⟨1309884724, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨491206708, 1019215872⟩, false, 22, 22⟩], 14⟩

theorem row8r9486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1398787858 2902376448 :=
  path (face J) hinv route8r9486 (by decide +kernel)

/-- Row (2,8), `t = 9962 + 19683z`: buyer `1468976914 + 2902376448z`. -/
def route8r9962 : Chain :=
  ⟨⟨1468976914, 2902376448⟩, 14,
    [⟨⟨1222766740, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨773782075, 1528823808⟩, false, 21, 21⟩], 14⟩

theorem row8r9962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1468976914 2902376448 :=
  path (face J) hinv route8r9962 (by decide +kernel)

/-- Row (2,8), `t = 10294 + 19683z`: buyer `1517932306 + 2902376448z`. -/
def route8r10294 : Chain :=
  ⟨⟨1517932306, 2902376448⟩, 14,
    [⟨⟨533046187, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨7403419, 14155776⟩, true, 19, 19⟩,
     ⟨⟨315879220, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1199353915, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r10294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1517932306 2902376448 :=
  path (face J) hinv route8r10294 (by decide +kernel)

/-- Row (2,8), `t = 10509 + 19683z`: buyer `1549635346 + 2902376448z`. -/
def route8r10509 : Chain :=
  ⟨⟨1549635346, 2902376448⟩, 14,
    [⟨⟨1289906290, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨322476571, 603979776⟩, false, 26, 26⟩], 14⟩

theorem row8r10509_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1549635346 2902376448 :=
  path (face J) hinv route8r10509 (by decide +kernel)

/-- Row (2,8), `t = 10839 + 19683z`: buyer `1598295826 + 2902376448z`. -/
def route8r10839 : Chain :=
  ⟨⟨1598295826, 2902376448⟩, 14,
    [⟨⟨315712756, 573308928⟩, true, 18, 18⟩,
     ⟨⟨1330411051, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨23386132, 42467328⟩, true, 19, 19⟩,
     ⟨⟨7795378, 14155776⟩, false, 19, 19⟩,
     ⟨⟨997808212, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r10839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1598295826 2902376448 :=
  path (face J) hinv route8r10839 (by decide +kernel)

/-- Row (2,8), `t = 11046 + 19683z`: buyer `1628819218 + 2902376448z`. -/
def route8r11046 : Chain :=
  ⟨⟨1628819218, 2902376448⟩, 14,
    [⟨⟨1447839307, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨254215954, 452984832⟩, true, 24, 24⟩,
     ⟨⟨1355818420, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r11046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1628819218 2902376448 :=
  path (face J) hinv route8r11046 (by decide +kernel)

/-- Row (2,8), `t = 11623 + 19683z`: buyer `1713901330 + 2902376448z`. -/
def route8r11623 : Chain :=
  ⟨⟨1713901330, 2902376448⟩, 14,
    [⟨⟨338548411, 573308928⟩, true, 18, 18⟩,
     ⟨⟨100310644, 169869312⟩, true, 21, 21⟩,
     ⟨⟨150465970, 254803968⟩, false, 20, 20⟩,
     ⟨⟨75233044, 127401984⟩, true, 19, 19⟩,
     ⟨⟨1426640212, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r11623_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1713901330 2902376448 :=
  path (face J) hinv route8r11623 (by decide +kernel)

/-- Row (2,8), `t = 11817 + 19683z`: buyer `1742507794 + 2902376448z`. -/
def route8r11817 : Chain :=
  ⟨⟨1742507794, 2902376448⟩, 14,
    [⟨⟨1631758555, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1450451890, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1450452043, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r11817_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1742507794 2902376448 :=
  path (face J) hinv route8r11817 (by decide +kernel)

/-- Row (2,8), `t = 12351 + 19683z`: buyer `1821249298 + 2902376448z`. -/
def route8r12351 : Chain :=
  ⟨⟨1821249298, 2902376448⟩, 14,
    [⟨⟨1618888267, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨5621140, 8957952⟩, true, 12, 12⟩,
     ⟨⟨1515995956, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r12351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1821249298 2902376448 :=
  path (face J) hinv route8r12351 (by decide +kernel)

/-- Row (2,8), `t = 12402 + 19683z`: buyer `1828769554 + 2902376448z`. -/
def route8r12402 : Chain :=
  ⟨⟨1828769554, 2902376448⟩, 14,
    [⟨⟨1083715291, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨190281970, 301989888⟩, true, 25, 25⟩,
     ⟨⟨570845899, 905969664⟩, false, 25, 25⟩,
     ⟨⟨428134420, 679477248⟩, true, 23, 23⟩,
     ⟨⟨642201652, 1019215872⟩, false, 22, 22⟩], 14⟩

theorem row8r12402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1828769554 2902376448 :=
  path (face J) hinv route8r12402 (by decide +kernel)

/-- Row (2,8), `t = 12481 + 19683z`: buyer `1840418578 + 2902376448z`. -/
def route8r12481 : Chain :=
  ⟨⟨1840418578, 2902376448⟩, 14,
    [⟨⟨646292395, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1531952434, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨121179826, 191102976⟩, false, 18, 18⟩,
     ⟨⟨1723446388, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1454157883, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r12481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1840418578 2902376448 :=
  path (face J) hinv route8r12481 (by decide +kernel)

/-- Row (2,8), `t = 12614 + 19683z`: buyer `1860030226 + 2902376448z`. -/
def route8r12614 : Chain :=
  ⟨⟨1860030226, 2902376448⟩, 14,
    [⟨⟨774138475, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1741811563, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r12614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1860030226 2902376448 :=
  path (face J) hinv route8r12614 (by decide +kernel)

/-- Row (2,8), `t = 13283 + 19683z`: buyer `1958678290 + 2902376448z`. -/
def route8r13283 : Chain :=
  ⟨⟨1958678290, 2902376448⟩, 14,
    [⟨⟨815195476, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1630391860, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨42988852, 63700992⟩, true, 18, 18⟩,
     ⟨⟨76424626, 113246208⟩, false, 22, 22⟩,
     ⟨⟨229273714, 339738624⟩, false, 22, 22⟩,
     ⟨⟨917094907, 1358954496⟩, false, 24, 24⟩], 14⟩

theorem row8r13283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1958678290 2902376448 :=
  path (face J) hinv route8r13283 (by decide +kernel)

/-- Row (2,8), `t = 13525 + 19683z`: buyer `1994362642 + 2902376448z`. -/
def route8r13525 : Chain :=
  ⟨⟨1994362642, 2902376448⟩, 14,
    [⟨⟨830047186, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1050528466, 1528823808⟩, false, 21, 21⟩], 14⟩

theorem row8r13525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1994362642 2902376448 :=
  path (face J) hinv route8r13525 (by decide +kernel)

/-- Row (2,8), `t = 13939 + 19683z`: buyer `2055409426 + 2902376448z`. -/
def route8r13939 : Chain :=
  ⟨⟨2055409426, 2902376448⟩, 14,
    [⟨⟨721789867, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1710909298, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨1624027195, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r13939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2055409426 2902376448 :=
  path (face J) hinv route8r13939 (by decide +kernel)

/-- Row (2,8), `t = 14214 + 19683z`: buyer `2095959826 + 2902376448z`. -/
def route8r14214 : Chain :=
  ⟨⟨2095959826, 2902376448⟩, 14,
    [⟨⟨1863075403, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨155256283, 214990848⟩, false, 15, 15⟩,
     ⟨⟨1744663195, 2415919104⟩, true, 28, 28⟩], 14⟩

theorem row8r14214_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2095959826 2902376448 :=
  path (face J) hinv route8r14214 (by decide +kernel)

/-- Row (2,8), `t = 14243 + 19683z`: buyer `2100236050 + 2902376448z`. -/
def route8r14243 : Chain :=
  ⟨⟨2100236050, 2902376448⟩, 14,
    [⟨⟨1311167026, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨327791755, 452984832⟩, false, 24, 24⟩,
     ⟨⟨874111348, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r14243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2100236050 2902376448 :=
  path (face J) hinv route8r14243 (by decide +kernel)

/-- Row (2,8), `t = 14427 + 19683z`: buyer `2127367954 + 2902376448z`. -/
def route8r14427 : Chain :=
  ⟨⟨2127367954, 2902376448⟩, 14,
    [⟨⟨1260662491, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨498039499, 679477248⟩, true, 23, 23⟩,
     ⟨⟨177280660, 241864704⟩, false, 12, 12⟩,
     ⟨⟨373529620, 509607936⟩, true, 21, 21⟩,
     ⟨⟨1770807115, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r14427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2127367954 2902376448 :=
  path (face J) hinv route8r14427 (by decide +kernel)

/-- Row (2,8), `t = 14497 + 19683z`: buyer `2137689874 + 2902376448z`. -/
def route8r14497 : Chain :=
  ⟨⟨2137689874, 2902376448⟩, 14,
    [⟨⟨1779399019, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1126025938, 1528823808⟩, false, 21, 21⟩], 14⟩

theorem row8r14497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2137689874 2902376448 :=
  path (face J) hinv route8r14497 (by decide +kernel)

/-- Row (2,8), `t = 14830 + 19683z`: buyer `2186792722 + 2902376448z`. -/
def route8r14830 : Chain :=
  ⟨⟨2186792722, 2902376448⟩, 14,
    [⟨⟨511951474, 679477248⟩, true, 23, 23⟩,
     ⟨⟨910135954, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1820271538, 2415919104⟩, false, 28, 28⟩,
     ⟨⟨455067883, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1687339, 2239488⟩, true, 10, 10⟩,
     ⟨⟨341300980, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1727836219, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r14830_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2186792722 2902376448 :=
  path (face J) hinv route8r14830 (by decide +kernel)

/-- Row (2,8), `t = 15225 + 19683z`: buyer `2245037842 + 2902376448z`. -/
def route8r15225 : Chain :=
  ⟨⟨2245037842, 2902376448⟩, 14,
    [⟨⟨1868754763, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1401566068, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r15225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2245037842 2902376448 :=
  path (face J) hinv route8r15225 (by decide +kernel)

/-- Row (2,8), `t = 15821 + 19683z`: buyer `2332921618 + 2902376448z`. -/
def route8r15821 : Chain :=
  ⟨⟨2332921618, 2902376448⟩, 14,
    [⟨⟨1092323611, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨38402002, 47775744⟩, true, 16, 16⟩,
     ⟨⟨242738578, 301989888⟩, false, 25, 25⟩,
     ⟨⟨1941908635, 2415919104⟩, true, 28, 28⟩], 14⟩

theorem row8r15821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2332921618 2902376448 :=
  path (face J) hinv route8r15821 (by decide +kernel)

/-- Row (2,8), `t = 16047 + 19683z`: buyer `2366246674 + 2902376448z`. -/
def route8r16047 : Chain :=
  ⟨⟨2366246674, 2902376448⟩, 14,
    [⟨⟨276981778, 339738624⟩, true, 22, 22⟩,
     ⟨⟨246205972, 301989888⟩, false, 25, 25⟩,
     ⟨⟨311604436, 382205952⟩, true, 19, 19⟩,
     ⟨⟨30775771, 37748736⟩, true, 22, 22⟩,
     ⟨⟨2434411, 2985984⟩, false, 12, 12⟩,
     ⟨⟨415472779, 509607936⟩, true, 21, 21⟩,
     ⟨⟨984824308, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨830945332, 1019215872⟩, false, 22, 22⟩], 14⟩

theorem row8r16047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2366246674 2902376448 :=
  path (face J) hinv route8r16047 (by decide +kernel)

/-- Row (2,8), `t = 16228 + 19683z`: buyer `2392936210 + 2902376448z`. -/
def route8r16228 : Chain :=
  ⟨⟨2392936210, 2902376448⟩, 14,
    [⟨⟨1991864395, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1493898292, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r16228_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2392936210 2902376448 :=
  path (face J) hinv route8r16228 (by decide +kernel)

/-- Row (2,8), `t = 16254 + 19683z`: buyer `2396770066 + 2902376448z`. -/
def route8r16254 : Chain :=
  ⟨⟨2396770066, 2902376448⟩, 14,
    [⟨⟨997527835, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨1893744244, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r16254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2396770066 2902376448 :=
  path (face J) hinv route8r16254 (by decide +kernel)

/-- Row (2,8), `t = 16497 + 19683z`: buyer `2432601874 + 2902376448z`. -/
def route8r16497 : Chain :=
  ⟨⟨2432601874, 2902376448⟩, 14,
    [⟨⟨1012440916, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨506220562, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1518661972, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨284749012, 339738624⟩, false, 22, 22⟩,
     ⟨⟨1138996027, 1358954496⟩, false, 24, 24⟩], 14⟩

theorem row8r16497_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2432601874 2902376448 :=
  path (face J) hinv route8r16497 (by decide +kernel)

/-- Row (2,8), `t = 16855 + 19683z`: buyer `2485391122 + 2902376448z`. -/
def route8r16855 : Chain :=
  ⟨⟨2485391122, 2902376448⟩, 14,
    [⟨⟨872784811, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨258602923, 301989888⟩, true, 25, 25⟩,
     ⟨⟨1034411698, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨163647154, 191102976⟩, false, 18, 18⟩,
     ⟨⟨2327426164, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨1963765819, 2293235712⟩, false, 20, 20⟩], 14⟩

theorem row8r16855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2485391122 2902376448 :=
  path (face J) hinv route8r16855 (by decide +kernel)

/-- Row (2,8), `t = 17041 + 19683z`: buyer `2512817938 + 2902376448z`. -/
def route8r17041 : Chain :=
  ⟨⟨2512817938, 2902376448⟩, 14,
    [⟨⟨1489077298, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨124089778, 143327232⟩, true, 16, 16⟩,
     ⟨⟨372269332, 429981696⟩, false, 16, 16⟩,
     ⟨⟨1045826578, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r17041_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2512817938 2902376448 :=
  path (face J) hinv route8r17041 (by decide +kernel)

/-- Row (2,8), `t = 17064 + 19683z`: buyer `2516209426 + 2902376448z`. -/
def route8r17064 : Chain :=
  ⟨⟨2516209426, 2902376448⟩, 14,
    [⟨⟨1178142868, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨2356285771, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨2094476203, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r17064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2516209426 2902376448 :=
  path (face J) hinv route8r17064 (by decide +kernel)

/-- Row (2,8), `t = 17400 + 19683z`: buyer `2565754642 + 2902376448z`. -/
def route8r17400 : Chain :=
  ⟨⟨2565754642, 2902376448⟩, 14,
    [⟨⟨506815732, 573308928⟩, true, 18, 18⟩,
     ⟨⟨901005787, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨35635483, 40310784⟩, true, 11, 11⟩,
     ⟨⟨1067858731, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1601787988, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r17400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2565754642 2902376448 :=
  path (face J) hinv route8r17400 (by decide +kernel)

/-- Row (2,8), `t = 17640 + 19683z`: buyer `2601144082 + 2902376448z`. -/
def route8r17640 : Chain :=
  ⟨⟨2601144082, 2902376448⟩, 14,
    [⟨⟨1541418715, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨2435822164, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨405970354, 452984832⟩, false, 24, 24⟩,
     ⟨⟨1082587627, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r17640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2601144082 2902376448 :=
  path (face J) hinv route8r17640 (by decide +kernel)

/-- Row (2,8), `t = 18242 + 19683z`: buyer `2689912594 + 2902376448z`. -/
def route8r18242 : Chain :=
  ⟨⟨2689912594, 2902376448⟩, 14,
    [⟨⟨1416908692, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨559766395, 603979776⟩, false, 26, 26⟩], 14⟩

theorem row8r18242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2689912594 2902376448 :=
  path (face J) hinv route8r18242 (by decide +kernel)

/-- Row (2,8), `t = 18439 + 19683z`: buyer `2718961426 + 2902376448z`. -/
def route8r18439 : Chain :=
  ⟨⟨2718961426, 2902376448⟩, 14,
    [⟨⟨2263245643, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1697434228, 1811939328⟩, false, 26, 26⟩], 14⟩

theorem row8r18439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2718961426 2902376448 :=
  path (face J) hinv route8r18439 (by decide +kernel)

/-- Row (2,8), `t = 18930 + 19683z`: buyer `2791362322 + 2902376448z`. -/
def route8r18930 : Chain :=
  ⟨⟨2791362322, 2902376448⟩, 14,
    [⟨⟨2481210955, 2579890176⟩, true, 17, 17⟩,
     ⟨⟨61264468, 63700992⟩, true, 18, 18⟩,
     ⟨⟨2323511668, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r18930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2791362322 2902376448 :=
  path (face J) hinv route8r18930 (by decide +kernel)

/-- Row (2,8), `t = 19042 + 19683z`: buyer `2807877394 + 2902376448z`. -/
def route8r19042 : Chain :=
  ⟨⟨2807877394, 2902376448⟩, 14,
    [⟨⟨986031019, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨1168629355, 1207959552⟩, false, 27, 27⟩], 14⟩

theorem row8r19042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2807877394 2902376448 :=
  path (face J) hinv route8r19042 (by decide +kernel)

/-- Row (2,8), `t = 19054 + 19683z`: buyer `2809646866 + 2902376448z`. -/
def route8r19054 : Chain :=
  ⟨⟨2809646866, 2902376448⟩, 14,
    [⟨⟨739989298, 764411904⟩, true, 20, 20⟩,
     ⟨⟨1169365780, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2338731604, 2415919104⟩, false, 28, 28⟩], 14⟩

theorem row8r19054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2809646866 2902376448 :=
  path (face J) hinv route8r19054 (by decide +kernel)

/-- Row (2,8), `t = 19439 + 19683z`: buyer `2866417426 + 2902376448z`. -/
def route8r19439 : Chain :=
  ⟨⟨2866417426, 2902376448⟩, 14,
    [⟨⟨596496763, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1509882427, 1528823808⟩, false, 21, 21⟩], 14⟩

theorem row8r19439_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2866417426 2902376448 :=
  path (face J) hinv route8r19439 (by decide +kernel)

/-- Row (2,8), `t = 19561 + 19683z`: buyer `2884407058 + 2902376448z`. -/
def route8r19561 : Chain :=
  ⟨⟨2884407058, 2902376448⟩, 14,
    [⟨⟨569759419, 573308928⟩, true, 18, 18⟩,
     ⟨⟨1350540820, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨1200480715, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨2701081684, 2717908992⟩, false, 25, 25⟩], 14⟩

theorem row8r19561_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 2884407058 2902376448 :=
  path (face J) hinv route8r19561 (by decide +kernel)

end CollatzConjecture.UnifiedTernary19683Rows78
