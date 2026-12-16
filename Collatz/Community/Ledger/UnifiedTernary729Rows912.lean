import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-729 lines on rows (2,9)-(2,12)

Formalizes the 80 exact face-price Bottom-helper paths of n-4d926c8692:
rows (2,9)-(2,12) at the listed `t (mod 729)` classes, each at every
Unified rank `WalletUnifiedResidual.V J`, via anton's landed
`WalletBottomFork.path`/`face` (V(J) map mali n-70e7a5cbda).
80 whole ternary progressions only (each 1/729 of its row parameter,
not lifts of the mod-243 classes of n-1c4052e950): no whole row is
closed, neither callback is discharged, and Collatz itself remains
open. Unified Height-1 alone would not prove Collatz; other Bottom
floors remain. Rows (2,13)-(2,15) at mod 729 are not included. -/

namespace CollatzConjecture.UnifiedTernary729Rows912
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,9), `t = 72 + 729z`: buyer `21475090 + 214990848z`. -/
def route9r72 : Chain :=
  ⟨⟨21475090, 214990848⟩, 15,
    [⟨⟨15082642, 150994944⟩, true, 24, 24⟩,
     ⟨⟨4772242, 47775744⟩, false, 16, 16⟩], 15⟩

theorem row9r72_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 21475090 214990848 :=
  path (face J) hinv route9r72 (by decide +kernel)

/-- Row (2,9), `t = 144 + 729z`: buyer `42708754 + 214990848z`. -/
def route9r144 : Chain :=
  ⟨⟨42708754, 214990848⟩, 15,
    [⟨⟨29995723, 150994944⟩, true, 24, 24⟩,
     ⟨⟨9490834, 47775744⟩, false, 16, 16⟩], 15⟩

theorem row9r144_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 42708754 214990848 :=
  path (face J) hinv route9r144 (by decide +kernel)

/-- Row (2,9), `t = 179 + 729z`: buyer `53030674 + 214990848z`. -/
def route9r179 : Chain :=
  ⟨⟨53030674, 214990848⟩, 15,
    [⟨⟨41900779, 169869312⟩, false, 21, 21⟩,
     ⟨⟨15712786, 63700992⟩, false, 18, 18⟩,
     ⟨⟨37245106, 150994944⟩, true, 24, 24⟩,
     ⟨⟨163675, 663552⟩, true, 13, 13⟩,
     ⟨⟨9311284, 37748736⟩, false, 22, 22⟩], 15⟩

theorem row9r179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 53030674 214990848 :=
  path (face J) hinv route9r179 (by decide +kernel)

/-- Row (2,9), `t = 224 + 729z`: buyer `66301714 + 214990848z`. -/
def route9r224 : Chain :=
  ⟨⟨66301714, 214990848⟩, 15,
    [⟨⟨8731090, 28311552⟩, true, 20, 20⟩,
     ⟨⟨46565812, 150994944⟩, false, 24, 24⟩], 15⟩

theorem row9r224_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 66301714 214990848 :=
  path (face J) hinv route9r224 (by decide +kernel)

/-- Row (2,9), `t = 301 + 729z`: buyer `89009938 + 214990848z`. -/
def route9r301 : Chain :=
  ⟨⟨89009938, 214990848⟩, 15,
    [⟨⟨62514523, 150994944⟩, false, 24, 24⟩], 15⟩

theorem row9r301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 89009938 214990848 :=
  path (face J) hinv route9r301 (by decide +kernel)

/-- Row (2,9), `t = 441 + 729z`: buyer `130297618 + 214990848z`. -/
def route9r441 : Chain :=
  ⟨⟨130297618, 214990848⟩, 15,
    [⟨⟨45756091, 75497472⟩, true, 23, 23⟩,
     ⟨⟨28955026, 47775744⟩, false, 16, 16⟩], 15⟩

theorem row9r441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130297618 214990848 :=
  path (face J) hinv route9r441 (by decide +kernel)

/-- Row (2,9), `t = 585 + 729z`: buyer `172764946 + 214990848z`. -/
def route9r585 : Chain :=
  ⟨⟨172764946, 214990848⟩, 15,
    [⟨⟨60669172, 75497472⟩, true, 23, 23⟩,
     ⟨⟨91003762, 113246208⟩, false, 22, 22⟩,
     ⟨⟨38392210, 47775744⟩, false, 16, 16⟩], 15⟩

theorem row9r585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172764946 214990848 :=
  path (face J) hinv route9r585 (by decide +kernel)

/-- Row (2,9), `t = 591 + 729z`: buyer `174534418 + 214990848z`. -/
def route9r591 : Chain :=
  ⟨⟨174534418, 214990848⟩, 15,
    [⟨⟨122581099, 150994944⟩, false, 24, 24⟩], 15⟩

theorem row9r591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174534418 214990848 :=
  path (face J) hinv route9r591 (by decide +kernel)

/-- Row (2,10), `t = 20 + 729z`: buyer `12185362 + 429981696z`. -/
def route10r20 : Chain :=
  ⟨⟨12185362, 429981696⟩, 16,
    [⟨⟨8558164, 301989888⟩, true, 25, 25⟩,
     ⟨⟨802324, 28311552⟩, false, 20, 20⟩,
     ⟨⟨802315, 28311552⟩, true, 20, 20⟩,
     ⟨⟨2707858, 95551488⟩, false, 17, 17⟩], 16⟩

theorem row10r20_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 12185362 429981696 :=
  path (face J) hinv route10r20 (by decide +kernel)

/-- Row (2,10), `t = 38 + 729z`: buyer `22802194 + 429981696z`. -/
def route10r38 : Chain :=
  ⟨⟨22802194, 429981696⟩, 16,
    [⟨⟨8007355, 150994944⟩, true, 24, 24⟩,
     ⟨⟨5067154, 95551488⟩, false, 17, 17⟩], 16⟩

theorem row10r38_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 22802194 429981696 :=
  path (face J) hinv route10r38 (by decide +kernel)

/-- Row (2,10), `t = 89 + 729z`: buyer `52883218 + 429981696z`. -/
def route10r89 : Chain :=
  ⟨⟨52883218, 429981696⟩, 16,
    [⟨⟨47007307, 382205952⟩, true, 19, 19⟩,
     ⟨⟨37141426, 301989888⟩, false, 25, 25⟩,
     ⟨⟨7834546, 63700992⟩, true, 18, 18⟩,
     ⟨⟨27856180, 226492416⟩, false, 23, 23⟩], 16⟩

theorem row10r89_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 52883218 429981696 :=
  path (face J) hinv route10r89 (by decide +kernel)

/-- Row (2,10), `t = 110 + 729z`: buyer `65269522 + 429981696z`. -/
def route10r110 : Chain :=
  ⟨⟨65269522, 429981696⟩, 16,
    [⟨⟨22920436, 150994944⟩, true, 24, 24⟩,
     ⟨⟨34380658, 226492416⟩, false, 23, 23⟩,
     ⟨⟨14504338, 95551488⟩, false, 17, 17⟩], 16⟩

theorem row10r110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 65269522 429981696 :=
  path (face J) hinv route10r110 (by decide +kernel)

/-- Row (2,10), `t = 113 + 729z`: buyer `67038994 + 429981696z`. -/
def route10r113 : Chain :=
  ⟨⟨67038994, 429981696⟩, 16,
    [⟨⟨47083627, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 67038994 429981696 :=
  path (face J) hinv route10r113 (by decide +kernel)

/-- Row (2,10), `t = 199 + 729z`: buyer `117763858 + 429981696z`. -/
def route10r199 : Chain :=
  ⟨⟨117763858, 429981696⟩, 16,
    [⟨⟨62031988, 226492416⟩, true, 23, 23⟩,
     ⟨⟨20677330, 75497472⟩, false, 23, 23⟩], 16⟩

theorem row10r199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117763858 429981696 :=
  path (face J) hinv route10r199 (by decide +kernel)

/-- Row (2,10), `t = 254 + 729z`: buyer `150204178 + 429981696z`. -/
def route10r254 : Chain :=
  ⟨⟨150204178, 429981696⟩, 16,
    [⟨⟨105493195, 301989888⟩, true, 25, 25⟩,
     ⟨⟨33378706, 95551488⟩, false, 17, 17⟩], 16⟩

theorem row10r254_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150204178 429981696 :=
  path (face J) hinv route10r254 (by decide +kernel)

/-- Row (2,10), `t = 294 + 729z`: buyer `173797138 + 429981696z`. -/
def route10r294 : Chain :=
  ⟨⟨173797138, 429981696⟩, 16,
    [⟨⟨22886866, 56623104⟩, true, 21, 21⟩,
     ⟨⟨122063284, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173797138 429981696 :=
  path (face J) hinv route10r294 (by decide +kernel)

/-- Row (2,10), `t = 326 + 729z`: buyer `192671506 + 429981696z`. -/
def route10r326 : Chain :=
  ⟨⟨192671506, 429981696⟩, 16,
    [⟨⟨162566578, 362797056⟩, false, 11, 11⟩,
     ⟨⟨135319348, 301989888⟩, true, 25, 25⟩,
     ⟨⟨12686194, 28311552⟩, true, 20, 20⟩,
     ⟨⟨19029268, 42467328⟩, false, 19, 19⟩,
     ⟨⟨16914907, 37748736⟩, true, 22, 22⟩,
     ⟨⟨42815890, 95551488⟩, false, 17, 17⟩], 16⟩

theorem row10r326_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192671506 429981696 :=
  path (face J) hinv route10r326 (by decide +kernel)

/-- Row (2,10), `t = 407 + 729z`: buyer `240447250 + 429981696z`. -/
def route10r407 : Chain :=
  ⟨⟨240447250, 429981696⟩, 16,
    [⟨⟨202877362, 362797056⟩, false, 11, 11⟩,
     ⟨⟨168873778, 301989888⟩, true, 25, 25⟩,
     ⟨⟨40074571, 71663616⟩, false, 15, 15⟩,
     ⟨⟨94991572, 169869312⟩, true, 21, 21⟩,
     ⟨⟨21109204, 37748736⟩, false, 22, 22⟩,
     ⟨⟨53432722, 95551488⟩, false, 17, 17⟩], 16⟩

theorem row10r407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 240447250 429981696 :=
  path (face J) hinv route10r407 (by decide +kernel)

/-- Row (2,10), `t = 552 + 729z`: buyer `325971730 + 429981696z`. -/
def route10r552 : Chain :=
  ⟨⟨325971730, 429981696⟩, 16,
    [⟨⟨275038642, 362797056⟩, false, 11, 11⟩,
     ⟨⟨96584212, 127401984⟩, true, 19, 19⟩,
     ⟨⟨228940363, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 325971730 429981696 :=
  path (face J) hinv route10r552 (by decide +kernel)

/-- Row (2,10), `t = 650 + 729z`: buyer `383774482 + 429981696z`. -/
def route10r650 : Chain :=
  ⟨⟨383774482, 429981696⟩, 16,
    [⟨⟨182142964, 204073344⟩, false, 7, 7⟩,
     ⟨⟨134768539, 150994944⟩, true, 24, 24⟩,
     ⟨⟨10660402, 11943936⟩, true, 14, 14⟩,
     ⟨⟨202152907, 226492416⟩, true, 23, 23⟩,
     ⟨⟨341133076, 382205952⟩, true, 19, 19⟩,
     ⟨⟨4211506, 4718592⟩, false, 19, 19⟩,
     ⟨⟨374779, 419904⟩, true, 6, 6⟩,
     ⟨⟨85283218, 95551488⟩, false, 17, 17⟩], 16⟩

theorem row10r650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 383774482 429981696 :=
  path (face J) hinv route10r650 (by decide +kernel)

/-- Row (2,10), `t = 697 + 729z`: buyer `411496210 + 429981696z`. -/
def route10r697 : Chain :=
  ⟨⟨411496210, 429981696⟩, 16,
    [⟨⟨289006939, 301989888⟩, false, 25, 25⟩], 16⟩

theorem row10r697_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411496210 429981696 :=
  path (face J) hinv route10r697 (by decide +kernel)

/-- Row (2,11), `t = 22 + 729z`: buyer `26046226 + 859963392z`. -/
def route11r22 : Chain :=
  ⟨⟨26046226, 859963392⟩, 17,
    [⟨⟨5144923, 169869312⟩, true, 21, 21⟩,
     ⟨⟨1143316, 37748736⟩, true, 22, 22⟩,
     ⟨⟨20582164, 679477248⟩, false, 23, 23⟩,
     ⟨⟨9146548, 301989888⟩, false, 25, 25⟩], 17⟩

theorem row11r22_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 26046226 859963392 :=
  path (face J) hinv route11r22 (by decide +kernel)

/-- Row (2,11), `t = 26 + 729z`: buyer `30764818 + 859963392z`. -/
def route11r26 : Chain :=
  ⟨⟨30764818, 859963392⟩, 17,
    [⟨⟨2563732, 71663616⟩, true, 15, 15⟩,
     ⟨⟨24308146, 679477248⟩, true, 23, 23⟩,
     ⟨⟨27346708, 764411904⟩, true, 20, 20⟩,
     ⟨⟨5401522, 150994944⟩, false, 24, 24⟩,
     ⟨⟨1350388, 37748736⟩, true, 22, 22⟩,
     ⟨⟨6836626, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r26_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 30764818 859963392 :=
  path (face J) hinv route11r26 (by decide +kernel)

/-- Row (2,11), `t = 44 + 729z`: buyer `51998482 + 859963392z`. -/
def route11r44 : Chain :=
  ⟨⟨51998482, 859963392⟩, 17,
    [⟨⟨4333204, 71663616⟩, true, 15, 15⟩,
     ⟨⟨4565035, 75497472⟩, true, 23, 23⟩,
     ⟨⟨46221076, 764411904⟩, true, 20, 20⟩,
     ⟨⟨18259732, 301989888⟩, false, 25, 25⟩,
     ⟨⟨11555218, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r44_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 51998482 859963392 :=
  path (face J) hinv route11r44 (by decide +kernel)

/-- Row (2,11), `t = 80 + 729z`: buyer `94465810 + 859963392z`. -/
def route11r80 : Chain :=
  ⟨⟨94465810, 859963392⟩, 17,
    [⟨⟨7872148, 71663616⟩, true, 15, 15⟩,
     ⟨⟨2624050, 23887872⟩, false, 15, 15⟩,
     ⟨⟨66346354, 603979776⟩, true, 26, 26⟩,
     ⟨⟨20992402, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r80_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 94465810 859963392 :=
  path (face J) hinv route11r80 (by decide +kernel)

/-- Row (2,11), `t = 94 + 729z`: buyer `110980882 + 859963392z`. -/
def route11r94 : Chain :=
  ⟨⟨110980882, 859963392⟩, 17,
    [⟨⟨32883211, 254803968⟩, true, 20, 20⟩,
     ⟨⟨2740267, 21233664⟩, true, 18, 18⟩,
     ⟨⟨77945419, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r94_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110980882 859963392 :=
  path (face J) hinv route11r94 (by decide +kernel)

/-- Row (2,11), `t = 136 + 729z`: buyer `160526098 + 859963392z`. -/
def route11r136 : Chain :=
  ⟨⟨160526098, 859963392⟩, 17,
    [⟨⟨112742578, 603979776⟩, true, 26, 26⟩,
     ⟨⟨495451, 2654208⟩, true, 15, 15⟩,
     ⟨⟨28185652, 150994944⟩, false, 24, 24⟩], 17⟩

theorem row11r136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160526098 859963392 :=
  path (face J) hinv route11r136 (by decide +kernel)

/-- Row (2,11), `t = 161 + 729z`: buyer `190017298 + 859963392z`. -/
def route11r161 : Chain :=
  ⟨⟨190017298, 859963392⟩, 17,
    [⟨⟨15834772, 71663616⟩, true, 15, 15⟩,
     ⟨⟨16681906, 75497472⟩, true, 23, 23⟩,
     ⟨⟨14075380, 63700992⟩, false, 18, 18⟩,
     ⟨⟨133455403, 603979776⟩, false, 26, 26⟩,
     ⟨⟨42226066, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190017298 859963392 :=
  path (face J) hinv route11r161 (by decide +kernel)

/-- Row (2,11), `t = 179 + 729z`: buyer `211250962 + 859963392z`. -/
def route11r179 : Chain :=
  ⟨⟨211250962, 859963392⟩, 17,
    [⟨⟨100261684, 408146688⟩, false, 8, 8⟩,
     ⟨⟨74184148, 301989888⟩, true, 25, 25⟩,
     ⟨⟨37092052, 150994944⟩, false, 24, 24⟩,
     ⟨⟨31296331, 127401984⟩, false, 19, 19⟩,
     ⟨⟨206299, 839808⟩, true, 7, 7⟩,
     ⟨⟨46944658, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 211250962 859963392 :=
  path (face J) hinv route11r179 (by decide +kernel)

/-- Row (2,11), `t = 221 + 729z`: buyer `260796178 + 859963392z`. -/
def route11r221 : Chain :=
  ⟨⟨260796178, 859963392⟩, 17,
    [⟨⟨21733012, 71663616⟩, true, 15, 15⟩,
     ⟨⟨45791371, 150994944⟩, true, 24, 24⟩,
     ⟨⟨183165490, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 260796178 859963392 :=
  path (face J) hinv route11r221 (by decide +kernel)

/-- Row (2,11), `t = 239 + 729z`: buyer `282029842 + 859963392z`. -/
def route11r239 : Chain :=
  ⟨⟨282029842, 859963392⟩, 17,
    [⟨⟨198078571, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r239_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 282029842 859963392 :=
  path (face J) hinv route11r239 (by decide +kernel)

/-- Row (2,11), `t = 269 + 729z`: buyer `317419282 + 859963392z`. -/
def route11r269 : Chain :=
  ⟨⟨317419282, 859963392⟩, 17,
    [⟨⟨26451604, 71663616⟩, true, 15, 15⟩,
     ⟨⟨250800562, 679477248⟩, true, 23, 23⟩,
     ⟨⟨222933844, 603979776⟩, true, 26, 26⟩,
     ⟨⟨489844, 1327104⟩, false, 14, 14⟩,
     ⟨⟨27866674, 75497472⟩, false, 23, 23⟩,
     ⟨⟨70537618, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 317419282 859963392 :=
  path (face J) hinv route11r269 (by decide +kernel)

/-- Row (2,11), `t = 282 + 729z`: buyer `332754706 + 859963392z`. -/
def route11r282 : Chain :=
  ⟨⟨332754706, 859963392⟩, 17,
    [⟨⟨175278196, 452984832⟩, true, 24, 24⟩,
     ⟨⟨58426066, 150994944⟩, false, 24, 24⟩], 17⟩

theorem row11r282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 332754706 859963392 :=
  path (face J) hinv route11r282 (by decide +kernel)

/-- Row (2,11), `t = 341 + 729z`: buyer `402353938 + 859963392z`. -/
def route11r341 : Chain :=
  ⟨⟨402353938, 859963392⟩, 17,
    [⟨⟨33529492, 71663616⟩, true, 15, 15⟩,
     ⟨⟨282586132, 603979776⟩, true, 26, 26⟩,
     ⟨⟨1103851, 2359296⟩, false, 18, 18⟩,
     ⟨⟨89411986, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 402353938 859963392 :=
  path (face J) hinv route11r341 (by decide +kernel)

/-- Row (2,11), `t = 422 + 729z`: buyer `497905426 + 859963392z`. -/
def route11r422 : Chain :=
  ⟨⟨497905426, 859963392⟩, 17,
    [⟨⟨41492116, 71663616⟩, true, 15, 15⟩,
     ⟨⟨349695019, 603979776⟩, true, 26, 26⟩,
     ⟨⟨442582804, 764411904⟩, true, 20, 20⟩,
     ⟨⟨3073483, 5308416⟩, true, 16, 16⟩,
     ⟨⟨110645650, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r422_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 497905426 859963392 :=
  path (face J) hinv route11r422 (by decide +kernel)

/-- Row (2,11), `t = 431 + 729z`: buyer `508522258 + 859963392z`. -/
def route11r431 : Chain :=
  ⟨⟨508522258, 859963392⟩, 17,
    [⟨⟨42376852, 71663616⟩, true, 15, 15⟩,
     ⟨⟨89287858, 150994944⟩, false, 24, 24⟩,
     ⟨⟨113004946, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 508522258 859963392 :=
  path (face J) hinv route11r431 (by decide +kernel)

/-- Row (2,11), `t = 503 + 729z`: buyer `593456914 + 859963392z`. -/
def route11r503 : Chain :=
  ⟨⟨593456914, 859963392⟩, 17,
    [⟨⟨49454740, 71663616⟩, true, 15, 15⟩,
     ⟨⟨416803762, 603979776⟩, false, 26, 26⟩,
     ⟨⟨131879314, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 593456914 859963392 :=
  path (face J) hinv route11r503 (by decide +kernel)

/-- Row (2,11), `t = 512 + 729z`: buyer `604073746 + 859963392z`. -/
def route11r512 : Chain :=
  ⟨⟨604073746, 859963392⟩, 17,
    [⟨⟨50339476, 71663616⟩, true, 15, 15⟩,
     ⟨⟨477292978, 679477248⟩, true, 23, 23⟩,
     ⟨⟨536954644, 764411904⟩, true, 20, 20⟩,
     ⟨⟨424259506, 603979776⟩, true, 26, 26⟩,
     ⟨⟨134238610, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 604073746 859963392 :=
  path (face J) hinv route11r512 (by decide +kernel)

/-- Row (2,11), `t = 530 + 729z`: buyer `625307410 + 859963392z`. -/
def route11r530 : Chain :=
  ⟨⟨625307410, 859963392⟩, 17,
    [⟨⟨52108948, 71663616⟩, true, 15, 15⟩,
     ⟨⟨219586699, 301989888⟩, true, 25, 25⟩,
     ⟨⟨329380075, 452984832⟩, true, 24, 24⟩,
     ⟨⟨175867732, 241864704⟩, true, 12, 12⟩,
     ⟨⟨138957202, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 625307410 859963392 :=
  path (face J) hinv route11r530 (by decide +kernel)

/-- Row (2,11), `t = 531 + 729z`: buyer `626487058 + 859963392z`. -/
def route11r531 : Chain :=
  ⟨⟨626487058, 859963392⟩, 17,
    [⟨⟨440001883, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r531_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 626487058 859963392 :=
  path (face J) hinv route11r531 (by decide +kernel)

/-- Row (2,11), `t = 549 + 729z`: buyer `647720722 + 859963392z`. -/
def route11r549 : Chain :=
  ⟨⟨647720722, 859963392⟩, 17,
    [⟨⟨191917234, 254803968⟩, true, 20, 20⟩,
     ⟨⟨575751700, 764411904⟩, false, 20, 20⟩,
     ⟨⟨42648274, 56623104⟩, true, 21, 21⟩,
     ⟨⟨454914964, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 647720722 859963392 :=
  path (face J) hinv route11r549 (by decide +kernel)

/-- Row (2,11), `t = 566 + 729z`: buyer `667774738 + 859963392z`. -/
def route11r566 : Chain :=
  ⟨⟨667774738, 859963392⟩, 17,
    [⟨⟨234499771, 301989888⟩, true, 25, 25⟩,
     ⟨⟨148394386, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 667774738 859963392 :=
  path (face J) hinv route11r566 (by decide +kernel)

/-- Row (2,11), `t = 620 + 729z`: buyer `731475730 + 859963392z`. -/
def route11r620 : Chain :=
  ⟨⟨731475730, 859963392⟩, 17,
    [⟨⟨60956308, 71663616⟩, true, 15, 15⟩,
     ⟨⟨121912651, 143327232⟩, false, 16, 16⟩,
     ⟨⟨256869451, 301989888⟩, true, 25, 25⟩,
     ⟨⟨128434708, 150994944⟩, false, 24, 24⟩,
     ⟨⟨365737906, 429981696⟩, true, 16, 16⟩,
     ⟨⟨162550162, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 731475730 859963392 :=
  path (face J) hinv route11r620 (by decide +kernel)

/-- Row (2,11), `t = 647 + 729z`: buyer `763326226 + 859963392z`. -/
def route11r647 : Chain :=
  ⟨⟨763326226, 859963392⟩, 17,
    [⟨⟨63610516, 71663616⟩, true, 15, 15⟩,
     ⟨⟨536108500, 603979776⟩, true, 26, 26⟩,
     ⟨⟨268054228, 301989888⟩, false, 25, 25⟩,
     ⟨⟨381663154, 429981696⟩, true, 16, 16⟩,
     ⟨⟨169628050, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 763326226 859963392 :=
  path (face J) hinv route11r647 (by decide +kernel)

/-- Row (2,11), `t = 665 + 729z`: buyer `784559890 + 859963392z`. -/
def route11r665 : Chain :=
  ⟨⟨784559890, 859963392⟩, 17,
    [⟨⟨65379988, 71663616⟩, true, 15, 15⟩,
     ⟨⟨34438843, 37748736⟩, false, 22, 22⟩,
     ⟨⟨174346642, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r665_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 784559890 859963392 :=
  path (face J) hinv route11r665 (by decide +kernel)

/-- Row (2,11), `t = 674 + 729z`: buyer `795176722 + 859963392z`. -/
def route11r674 : Chain :=
  ⟨⟨795176722, 859963392⟩, 17,
    [⟨⟨558478027, 603979776⟩, true, 26, 26⟩,
     ⟨⟨176705938, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 795176722 859963392 :=
  path (face J) hinv route11r674 (by decide +kernel)

/-- Row (2,11), `t = 692 + 729z`: buyer `816410386 + 859963392z`. -/
def route11r692 : Chain :=
  ⟨⟨816410386, 859963392⟩, 17,
    [⟨⟨68034196, 71663616⟩, true, 15, 15⟩,
     ⟨⟨143347771, 150994944⟩, false, 24, 24⟩,
     ⟨⟨38269234, 40310784⟩, false, 11, 11⟩,
     ⟨⟨35836939, 37748736⟩, true, 22, 22⟩,
     ⟨⟨80633044, 84934656⟩, false, 20, 20⟩,
     ⟨⟨34017067, 35831808⟩, true, 14, 14⟩,
     ⟨⟨797275, 839808⟩, true, 7, 7⟩,
     ⟨⟨181424530, 191102976⟩, false, 18, 18⟩], 17⟩

theorem row11r692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 816410386 859963392 :=
  path (face J) hinv route11r692 (by decide +kernel)

/-- Row (2,11), `t = 694 + 729z`: buyer `818769682 + 859963392z`. -/
def route11r694 : Chain :=
  ⟨⟨818769682, 859963392⟩, 17,
    [⟨⟨107821522, 113246208⟩, true, 22, 22⟩,
     ⟨⟨575048116, 603979776⟩, false, 26, 26⟩], 17⟩

theorem row11r694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 818769682 859963392 :=
  path (face J) hinv route11r694 (by decide +kernel)

/-- Row (2,11), `t = 715 + 729z`: buyer `843542290 + 859963392z`. -/
def route11r715 : Chain :=
  ⟨⟨843542290, 859963392⟩, 17,
    [⟨⟨249938443, 254803968⟩, true, 20, 20⟩,
     ⟨⟨39541042, 40310784⟩, false, 11, 11⟩,
     ⟨⟨74055826, 75497472⟩, false, 23, 23⟩,
     ⟨⟨296223355, 301989888⟩, false, 25, 25⟩], 17⟩

theorem row11r715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 843542290 859963392 :=
  path (face J) hinv route11r715 (by decide +kernel)

/-- Row (2,12), `t = 33 + 729z`: buyer `78540562 + 1719926784z`. -/
def route12r33 : Chain :=
  ⟨⟨78540562, 1719926784⟩, 18,
    [⟨⟨2181682, 47775744⟩, true, 16, 16⟩,
     ⟨⟨13790386, 301989888⟩, false, 25, 25⟩,
     ⟨⟨17453458, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r33_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 78540562 1719926784 :=
  path (face J) hinv route12r33 (by decide +kernel)

/-- Row (2,12), `t = 42 + 729z`: buyer `99774226 + 1719926784z`. -/
def route12r42 : Chain :=
  ⟨⟨99774226, 1719926784⟩, 18,
    [⟨⟨2771506, 47775744⟩, true, 16, 16⟩,
     ⟨⟨14781403, 254803968⟩, true, 20, 20⟩,
     ⟨⟨70074811, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨22172050, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r42_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 99774226 1719926784 :=
  path (face J) hinv route12r42 (by decide +kernel)

/-- Row (2,12), `t = 69 + 729z`: buyer `163475218 + 1719926784z`. -/
def route12r69 : Chain :=
  ⟨⟨163475218, 1719926784⟩, 18,
    [⟨⟨64582795, 679477248⟩, false, 23, 23⟩,
     ⟨⟨114813874, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨36327826, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r69_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163475218 1719926784 :=
  path (face J) hinv route12r69 (by decide +kernel)

/-- Row (2,12), `t = 83 + 729z`: buyer `196505362 + 1719926784z`. -/
def route12r83 : Chain :=
  ⟨⟨196505362, 1719926784⟩, 18,
    [⟨⟨138011995, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r83_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196505362 1719926784 :=
  path (face J) hinv route12r83 (by decide +kernel)

/-- Row (2,12), `t = 141 + 729z`: buyer `333344530 + 1719926784z`. -/
def route12r141 : Chain :=
  ⟨⟨333344530, 1719926784⟩, 18,
    [⟨⟨9259570, 47775744⟩, true, 16, 16⟩,
     ⟨⟨27778708, 143327232⟩, false, 16, 16⟩,
     ⟨⟨58529620, 301989888⟩, true, 25, 25⟩,
     ⟨⟨234116884, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨14632363, 75497472⟩, true, 23, 23⟩,
     ⟨⟨325531, 1679616⟩, true, 8, 8⟩,
     ⟨⟨74076562, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 333344530 1719926784 :=
  path (face J) hinv route12r141 (by decide +kernel)

/-- Row (2,12), `t = 174 + 729z`: buyer `411201298 + 1719926784z`. -/
def route12r174 : Chain :=
  ⟨⟨411201298, 1719926784⟩, 18,
    [⟨⟨365512267, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨72199954, 301989888⟩, true, 25, 25⟩,
     ⟨⟨60918715, 254803968⟩, false, 20, 20⟩,
     ⟨⟨60918706, 254803968⟩, true, 20, 20⟩,
     ⟨⟨216599860, 905969664⟩, false, 25, 25⟩], 18⟩

theorem row12r174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 411201298 1719926784 :=
  path (face J) hinv route12r174 (by decide +kernel)

/-- Row (2,12), `t = 175 + 729z`: buyer `413560594 + 1719926784z`. -/
def route12r175 : Chain :=
  ⟨⟨413560594, 1719926784⟩, 18,
    [⟨⟨348941746, 1451188224⟩, false, 13, 13⟩,
     ⟨⟨122536468, 509607936⟩, true, 21, 21⟩,
     ⟨⟨326764018, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨174470923, 725594112⟩, false, 12, 12⟩,
     ⟨⟨19385650, 80621568⟩, false, 12, 12⟩,
     ⟨⟨36307090, 150994944⟩, false, 24, 24⟩,
     ⟨⟨145228411, 603979776⟩, false, 26, 26⟩], 18⟩

theorem row12r175_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 413560594 1719926784 :=
  path (face J) hinv route12r175 (by decide +kernel)

/-- Row (2,12), `t = 204 + 729z`: buyer `481980178 + 1719926784z`. -/
def route12r204 : Chain :=
  ⟨⟨481980178, 1719926784⟩, 18,
    [⟨⟨13388338, 47775744⟩, true, 16, 16⟩,
     ⟨⟨60247540, 214990848⟩, false, 15, 15⟩,
     ⟨⟨169255090, 603979776⟩, true, 26, 26⟩,
     ⟨⟨428427028, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨169254676, 603979776⟩, false, 26, 26⟩,
     ⟨⟨107106706, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 481980178 1719926784 :=
  path (face J) hinv route12r204 (by decide +kernel)

/-- Row (2,12), `t = 222 + 729z`: buyer `524447506 + 1719926784z`. -/
def route12r222 : Chain :=
  ⟨⟨524447506, 1719926784⟩, 18,
    [⟨⟨368336242, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨116543890, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 524447506 1719926784 :=
  path (face J) hinv route12r222 (by decide +kernel)

/-- Row (2,12), `t = 229 + 729z`: buyer `540962578 + 1719926784z`. -/
def route12r229 : Chain :=
  ⟨⟨540962578, 1719926784⟩, 18,
    [⟨⟨53428402, 169869312⟩, true, 21, 21⟩,
     ⟨⟨379935307, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 540962578 1719926784 :=
  path (face J) hinv route12r229 (by decide +kernel)

/-- Row (2,12), `t = 312 + 729z`: buyer `736784146 + 1719926784z`. -/
def route12r312 : Chain :=
  ⟨⟨736784146, 1719926784⟩, 18,
    [⟨⟨291075211, 679477248⟩, false, 23, 23⟩,
     ⟨⟨109153243, 254803968⟩, true, 20, 20⟩,
     ⟨⟨517467250, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨4548052, 10616832⟩, true, 17, 17⟩,
     ⟨⟨8085268, 18874368⟩, false, 21, 21⟩,
     ⟨⟨4548043, 10616832⟩, true, 17, 17⟩,
     ⟨⟨163729810, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 736784146 1719926784 :=
  path (face J) hinv route12r312 (by decide +kernel)

/-- Row (2,12), `t = 323 + 729z`: buyer `762736402 + 1719926784z`. -/
def route12r323 : Chain :=
  ⟨⟨762736402, 1719926784⟩, 18,
    [⟨⟨150663979, 339738624⟩, true, 22, 22⟩,
     ⟨⟨401770162, 905969664⟩, false, 25, 25⟩,
     ⟨⟨56498932, 127401984⟩, true, 19, 19⟩,
     ⟨⟨169497010, 382205952⟩, true, 19, 19⟩,
     ⟨⟨133923538, 301989888⟩, false, 25, 25⟩], 18⟩

theorem row12r323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 762736402 1719926784 :=
  path (face J) hinv route12r323 (by decide +kernel)

/-- Row (2,12), `t = 376 + 729z`: buyer `887779090 + 1719926784z`. -/
def route12r376 : Chain :=
  ⟨⟨887779090, 1719926784⟩, 18,
    [⟨⟨623515627, 1207959552⟩, true, 27, 27⟩], 18⟩

theorem row12r376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 887779090 1719926784 :=
  path (face J) hinv route12r376 (by decide +kernel)

/-- Row (2,12), `t = 384 + 729z`: buyer `906653458 + 1719926784z`. -/
def route12r384 : Chain :=
  ⟨⟨906653458, 1719926784⟩, 18,
    [⟨⟨25184818, 47775744⟩, true, 16, 16⟩,
     ⟨⟨159192946, 301989888⟩, true, 25, 25⟩,
     ⟨⟨805914388, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨22386484, 42467328⟩, false, 19, 19⟩,
     ⟨⟨2988235, 5668704⟩, true, 5, 5⟩,
     ⟨⟨885403, 1679616⟩, true, 8, 8⟩,
     ⟨⟨201478546, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 906653458 1719926784 :=
  path (face J) hinv route12r384 (by decide +kernel)

/-- Row (2,12), `t = 417 + 729z`: buyer `984510226 + 1719926784z`. -/
def route12r417 : Chain :=
  ⟨⟨984510226, 1719926784⟩, 18,
    [⟨⟨875120203, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨24308875, 42467328⟩, true, 19, 19⟩,
     ⟨⟨691453099, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨518589748, 905969664⟩, false, 25, 25⟩], 18⟩

theorem row12r417_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 984510226 1719926784 :=
  path (face J) hinv route12r417 (by decide +kernel)

/-- Row (2,12), `t = 438 + 729z`: buyer `1034055442 + 1719926784z`. -/
def route12r438 : Chain :=
  ⟨⟨1034055442, 1719926784⟩, 18,
    [⟨⟨28723762, 47775744⟩, true, 16, 16⟩,
     ⟨⟨363125179, 603979776⟩, true, 26, 26⟩,
     ⟨⟨306386875, 509607936⟩, true, 21, 21⟩,
     ⟨⟨229790098, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1034055442 1719926784 :=
  path (face J) hinv route12r438 (by decide +kernel)

/-- Row (2,12), `t = 447 + 729z`: buyer `1055289106 + 1719926784z`. -/
def route12r447 : Chain :=
  ⟨⟨1055289106, 1719926784⟩, 18,
    [⟨⟨29313586, 47775744⟩, true, 16, 16⟩,
     ⟨⟨370581643, 603979776⟩, true, 26, 26⟩,
     ⟨⟨555872491, 905969664⟩, true, 25, 25⟩,
     ⟨⟨296800084, 483729408⟩, true, 13, 13⟩,
     ⟨⟨234508690, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1055289106 1719926784 :=
  path (face J) hinv route12r447 (by decide +kernel)

/-- Row (2,12), `t = 465 + 729z`: buyer `1097756434 + 1719926784z`. -/
def route12r465 : Chain :=
  ⟨⟨1097756434, 1719926784⟩, 18,
    [⟨⟨385494715, 603979776⟩, true, 26, 26⟩,
     ⟨⟨243945874, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r465_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1097756434 1719926784 :=
  path (face J) hinv route12r465 (by decide +kernel)

/-- Row (2,12), `t = 467 + 729z`: buyer `1102475026 + 1719926784z`. -/
def route12r467 : Chain :=
  ⟨⟨1102475026, 1719926784⟩, 18,
    [⟨⟨871091380, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨217772884, 339738624⟩, true, 22, 22⟩,
     ⟨⟨6805396, 10616832⟩, false, 17, 17⟩,
     ⟨⟨1076635, 1679616⟩, true, 8, 8⟩,
     ⟨⟨387151723, 603979776⟩, false, 26, 26⟩], 18⟩

theorem row12r467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1102475026 1719926784 :=
  path (face J) hinv route12r467 (by decide +kernel)

/-- Row (2,12), `t = 519 + 729z`: buyer `1225158418 + 1719926784z`. -/
def route12r519 : Chain :=
  ⟨⟨1225158418, 1719926784⟩, 18,
    [⟨⟨860467915, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨272257426, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1225158418 1719926784 :=
  path (face J) hinv route12r519 (by decide +kernel)

/-- Row (2,12), `t = 528 + 729z`: buyer `1246392082 + 1719926784z`. -/
def route12r528 : Chain :=
  ⟨⟨1246392082, 1719926784⟩, 18,
    [⟨⟨34622002, 47775744⟩, true, 16, 16⟩,
     ⟨⟨437690539, 603979776⟩, true, 26, 26⟩,
     ⟨⟨184650571, 254803968⟩, false, 20, 20⟩,
     ⟨⟨1217179, 1679616⟩, true, 8, 8⟩,
     ⟨⟨276976018, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1246392082 1719926784 :=
  path (face J) hinv route12r528 (by decide +kernel)

/-- Row (2,12), `t = 529 + 729z`: buyer `1248751378 + 1719926784z`. -/
def route12r529 : Chain :=
  ⟨⟨1248751378, 1719926784⟩, 18,
    [⟨⟨164444626, 226492416⟩, true, 23, 23⟩,
     ⟨⟨877038004, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1248751378 1719926784 :=
  path (face J) hinv route12r529 (by decide +kernel)

/-- Row (2,12), `t = 546 + 729z`: buyer `1288859410 + 1719926784z`. -/
def route12r546 : Chain :=
  ⟨⟨1288859410, 1719926784⟩, 18,
    [⟨⟨35801650, 47775744⟩, true, 16, 16⟩,
     ⟨⟨7071931, 9437184⟩, true, 20, 20⟩,
     ⟨⟨127294795, 169869312⟩, false, 21, 21⟩,
     ⟨⟨509179186, 679477248⟩, true, 23, 23⟩,
     ⟨⟨67967218, 90699264⟩, false, 9, 9⟩,
     ⟨⟨966644875, 1289945088⟩, false, 16, 16⟩,
     ⟨⟨286413202, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1288859410 1719926784 :=
  path (face J) hinv route12r546 (by decide +kernel)

/-- Row (2,12), `t = 555 + 729z`: buyer `1310093074 + 1719926784z`. -/
def route12r555 : Chain :=
  ⟨⟨1310093074, 1719926784⟩, 18,
    [⟨⟨517567627, 679477248⟩, false, 23, 23⟩,
     ⟨⟨194087899, 254803968⟩, true, 20, 20⟩,
     ⟨⟨460060210, 603979776⟩, false, 26, 26⟩,
     ⟨⟨291131794, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1310093074 1719926784 :=
  path (face J) hinv route12r555 (by decide +kernel)

/-- Row (2,12), `t = 627 + 729z`: buyer `1479962386 + 1719926784z`. -/
def route12r627 : Chain :=
  ⟨⟨1479962386, 1719926784⟩, 18,
    [⟨⟨41110066, 47775744⟩, true, 16, 16⟩,
     ⟨⟨129928114, 150994944⟩, true, 24, 24⟩,
     ⟨⟨109626868, 127401984⟩, false, 19, 19⟩,
     ⟨⟨1039425067, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨328880530, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1479962386 1719926784 :=
  path (face J) hinv route12r627 (by decide +kernel)

/-- Row (2,12), `t = 666 + 729z`: buyer `1571974930 + 1719926784z`. -/
def route12r666 : Chain :=
  ⟨⟨1571974930, 1719926784⟩, 18,
    [⟨⟨1104048235, 1207959552⟩, false, 27, 27⟩], 18⟩

theorem row12r666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1571974930 1719926784 :=
  path (face J) hinv route12r666 (by decide +kernel)

/-- Row (2,12), `t = 667 + 729z`: buyer `1574334226 + 1719926784z`. -/
def route12r667 : Chain :=
  ⟨⟨1574334226, 1719926784⟩, 18,
    [⟨⟨1105705243, 1207959552⟩, true, 27, 27⟩], 18⟩

theorem row12r667_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1574334226 1719926784 :=
  path (face J) hinv route12r667 (by decide +kernel)

/-- Row (2,12), `t = 674 + 729z`: buyer `1590849298 + 1719926784z`. -/
def route12r674 : Chain :=
  ⟨⟨1590849298, 1719926784⟩, 18,
    [⟨⟨1117304308, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨353522098, 382205952⟩, false, 19, 19⟩,
     ⟨⟨19640107, 21233664⟩, true, 18, 18⟩,
     ⟨⟨418989115, 452984832⟩, false, 24, 24⟩], 18⟩

theorem row12r674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1590849298 1719926784 :=
  path (face J) hinv route12r674 (by decide +kernel)

/-- Row (2,12), `t = 681 + 729z`: buyer `1607364370 + 1719926784z`. -/
def route12r681 : Chain :=
  ⟨⟨1607364370, 1719926784⟩, 18,
    [⟨⟨44649010, 47775744⟩, true, 16, 16⟩,
     ⟨⟨1270016434, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨1128903508, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨2480500, 2654208⟩, false, 15, 15⟩,
     ⟨⟨141112882, 150994944⟩, false, 24, 24⟩,
     ⟨⟨357192082, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1607364370 1719926784 :=
  path (face J) hinv route12r681 (by decide +kernel)

/-- Row (2,12), `t = 708 + 729z`: buyer `1671065362 + 1719926784z`. -/
def route12r708 : Chain :=
  ⟨⟨1671065362, 1719926784⟩, 18,
    [⟨⟨46418482, 47775744⟩, true, 16, 16⟩,
     ⟨⟨1173642715, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨880231627, 905969664⟩, false, 25, 25⟩,
     ⟨⟨1631899, 1679616⟩, true, 8, 8⟩,
     ⟨⟨371347858, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r708_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1671065362 1719926784 :=
  path (face J) hinv route12r708 (by decide +kernel)

/-- Row (2,12), `t = 717 + 729z`: buyer `1692299026 + 1719926784z`. -/
def route12r717 : Chain :=
  ⟨⟨1692299026, 1719926784⟩, 18,
    [⟨⟨668562571, 679477248⟩, false, 23, 23⟩,
     ⟨⟨141024916, 143327232⟩, false, 16, 16⟩,
     ⟨⟨100397620, 102036672⟩, false, 6, 6⟩,
     ⟨⟨501421915, 509607936⟩, false, 21, 21⟩,
     ⟨⟨1188555634, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨594277876, 603979776⟩, false, 26, 26⟩,
     ⟨⟨376066450, 382205952⟩, false, 19, 19⟩], 18⟩

theorem row12r717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 1692299026 1719926784 :=
  path (face J) hinv route12r717 (by decide +kernel)

end CollatzConjecture.UnifiedTernary729Rows912
