import Collatz.Community.Ledger.WalletBottomFork
/-! # Unified ternary mod-177147 line on row (2,11) part B: 1004 of 2009 new classes

Formalizes part B of the 2009 new exact face-price Bottom-helper
paths of n-e57ab50f6f on row (2,11) (t mod 177147 listed in the
findings note), each at every Unified rank `WalletUnifiedResidual.V J`,
via anton's landed `WalletBottomFork.path`/`face` (V(J) map mali
n-70e7a5cbda). 1004 whole ternary progressions only (each
1/177147 of its row parameter, not lifts of the 11285 mod-59049
classes, whose 33855 lifts are excluded; parents 1016, 1489, 7605, 10178, 11951, 15407, 15688, 16741, 22117, 23534, 24909, 28243, 28754, 29568, 29769, 34756, 37596, 40382, 48437, 48601, 49049, 51317, 52586, 53918 mod 59049
have all three lifts paid by separate certificates without a
mod-59049 certificate): no whole row is closed, neither callback
is discharged, and Collatz itself remains open. Unified Height-1
alone would not prove Collatz; other Bottom floors remain.
Binary overlap not computed, no net coverage claimed. -/

namespace CollatzConjecture.UnifiedTernary177147Row11B
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- Row (2,11), `t = 86407 + 177147z`: buyer `101929938706 + 208971104256z`. -/
def route11r86407 : Chain :=
  ⟨⟨101929938706, 208971104256⟩, 17,
    [⟨⟨47725769179, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨1988573716, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨5825899, 11943936⟩, false, 14, 14⟩,
     ⟨⟨75418499467, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r86407_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101929938706 208971104256 :=
  path (face J) hinv route11r86407 (by decide +kernel)

/-- Row (2,11), `t = 86410 + 177147z`: buyer `101933477650 + 208971104256z`. -/
def route11r86410 : Chain :=
  ⟨⟨101933477650, 208971104256⟩, 17,
    [⟨⟨37710558955, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨80540031700, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨56565838450, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨71591139307, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r86410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101933477650 208971104256 :=
  path (face J) hinv route11r86410 (by decide +kernel)

/-- Row (2,11), `t = 86412 + 177147z`: buyer `101935836946 + 208971104256z`. -/
def route11r86412 : Chain :=
  ⟨⟨101935836946, 208971104256⟩, 17,
    [⟨⟨31819020571, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨4778242354, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨75422863540, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨29495323, 60466176⟩, false, 10, 10⟩,
     ⟨⟨56567147707, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r86412_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101935836946 208971104256 :=
  path (face J) hinv route11r86412 (by decide +kernel)

/-- Row (2,11), `t = 86430 + 177147z`: buyer `101957070610 + 208971104256z`. -/
def route11r86430 : Chain :=
  ⟨⟨101957070610, 208971104256⟩, 17,
    [⟨⟨53705782027, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨37719287218, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨75438574507, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨80558673076, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨23869236466, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r86430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 101957070610 208971104256 :=
  path (face J) hinv route11r86430 (by decide +kernel)

/-- Row (2,11), `t = 86659 + 177147z`: buyer `102227210002 + 208971104256z`. -/
def route11r86659 : Chain :=
  ⟨⟨102227210002, 208971104256⟩, 17,
    [⟨⟨80772116500, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨31909971988, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨2363701627, 4831838208⟩, false, 29, 29⟩], 17⟩

theorem row11r86659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102227210002 208971104256 :=
  path (face J) hinv route11r86659 (by decide +kernel)

/-- Row (2,11), `t = 86712 + 177147z`: buyer `102289731346 + 208971104256z`. -/
def route11r86712 : Chain :=
  ⟨⟨102289731346, 208971104256⟩, 17,
    [⟨⟨53881010731, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1894254283, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨22731051403, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨37842355963, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨80821516123, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r86712_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102289731346 208971104256 :=
  path (face J) hinv route11r86712 (by decide +kernel)

/-- Row (2,11), `t = 86749 + 177147z`: buyer `102333378322 + 208971104256z`. -/
def route11r86749 : Chain :=
  ⟨⟨102333378322, 208971104256⟩, 17,
    [⟨⟨75717006571, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r86749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102333378322 208971104256 :=
  path (face J) hinv route11r86749 (by decide +kernel)

/-- Row (2,11), `t = 87081 + 177147z`: buyer `102725021458 + 208971104256z`. -/
def route11r87081 : Chain :=
  ⟨⟨102725021458, 208971104256⟩, 17,
    [⟨⟨48098043883, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨19001696347, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r87081_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102725021458 208971104256 :=
  path (face J) hinv route11r87081 (by decide +kernel)

/-- Row (2,11), `t = 87226 + 177147z`: buyer `102896070418 + 208971104256z`. -/
def route11r87226 : Chain :=
  ⟨⟨102896070418, 208971104256⟩, 17,
    [⟨⟨27100199602, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6022266580, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨76133345419, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r87226_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102896070418 208971104256 :=
  path (face J) hinv route11r87226 (by decide +kernel)

/-- Row (2,11), `t = 87244 + 177147z`: buyer `102917304082 + 208971104256z`. -/
def route11r87244 : Chain :=
  ⟨⟨102917304082, 208971104256⟩, 17,
    [⟨⟨54211584043, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2379657979, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨57111791563, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨148728619, 301989888⟩, false, 25, 25⟩,
     ⟨⟨4759316020, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r87244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102917304082 208971104256 :=
  path (face J) hinv route11r87244 (by decide +kernel)

/-- Row (2,11), `t = 87292 + 177147z`: buyer `102973927186 + 208971104256z`. -/
def route11r87292 : Chain :=
  ⟨⟨102973927186, 208971104256⟩, 17,
    [⟨⟨85714821019, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4826902834, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨38095475986, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨28571607019, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r87292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 102973927186 208971104256 :=
  path (face J) hinv route11r87292 (by decide +kernel)

/-- Row (2,11), `t = 87354 + 177147z`: buyer `103047065362 + 208971104256z`. -/
def route11r87354 : Chain :=
  ⟨⟨103047065362, 208971104256⟩, 17,
    [⟨⟨30532463794, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨57183800491, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨76245067378, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r87354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103047065362 208971104256 :=
  path (face J) hinv route11r87354 (by decide +kernel)

/-- Row (2,11), `t = 87361 + 177147z`: buyer `103055322898 + 208971104256z`. -/
def route11r87361 : Chain :=
  ⟨⟨103055322898, 208971104256⟩, 17,
    [⟨⟨86952928690, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨76251177163, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3574273906, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨19062791956, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨76251177172, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r87361_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103055322898 208971104256 :=
  path (face J) hinv route11r87361 (by decide +kernel)

/-- Row (2,11), `t = 87575 + 177147z`: buyer `103307767570 + 208971104256z`. -/
def route11r87575 : Chain :=
  ⟨⟨103307767570, 208971104256⟩, 17,
    [⟨⟨8608980628, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨8061816340, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨19109490580, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨36278173522, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r87575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103307767570 208971104256 :=
  path (face J) hinv route11r87575 (by decide +kernel)

/-- Row (2,11), `t = 87577 + 177147z`: buyer `103310126866 + 208971104256z`. -/
def route11r87577 : Chain :=
  ⟨⟨103310126866, 208971104256⟩, 17,
    [⟨⟨81627754555, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨38219853979, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9069750514, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨21498667867, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r87577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103310126866 208971104256 :=
  path (face J) hinv route11r87577 (by decide +kernel)

/-- Row (2,11), `t = 87603 + 177147z`: buyer `103340797714 + 208971104256z`. -/
def route11r87603 : Chain :=
  ⟨⟨103340797714, 208971104256⟩, 17,
    [⟨⟨14336700274, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨76462401556, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨38231200747, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r87603_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103340797714 208971104256 :=
  path (face J) hinv route11r87603 (by decide +kernel)

/-- Row (2,11), `t = 87626 + 177147z`: buyer `103367929618 + 208971104256z`. -/
def route11r87626 : Chain :=
  ⟨⟨103367929618, 208971104256⟩, 17,
    [⟨⟨91882604107, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨38241238267, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r87626_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103367929618 208971104256 :=
  path (face J) hinv route11r87626 (by decide +kernel)

/-- Row (2,11), `t = 87634 + 177147z`: buyer `103377366802 + 208971104256z`. -/
def route11r87634 : Chain :=
  ⟨⟨103377366802, 208971104256⟩, 17,
    [⟨⟨61260661810, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨4780591156, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨76489459156, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r87634_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103377366802 208971104256 :=
  path (face J) hinv route11r87634 (by decide +kernel)

/-- Row (2,11), `t = 87803 + 177147z`: buyer `103576727314 + 208971104256z`. -/
def route11r87803 : Chain :=
  ⟨⟨103576727314, 208971104256⟩, 17,
    [⟨⟨8631393940, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨38318483476, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨23017050514, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r87803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103576727314 208971104256 :=
  path (face J) hinv route11r87803 (by decide +kernel)

/-- Row (2,11), `t = 87805 + 177147z`: buyer `103579086610 + 208971104256z`. -/
def route11r87805 : Chain :=
  ⟨⟨103579086610, 208971104256⟩, 17,
    [⟨⟨19159678162, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨14565809044, 29386561536⟩, true, 11, 11⟩,
     ⟨⟨21554637940, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨40920133195, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨1796219803, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨32331956923, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r87805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103579086610 208971104256 :=
  path (face J) hinv route11r87805 (by decide +kernel)

/-- Row (2,11), `t = 87874 + 177147z`: buyer `103660482322 + 208971104256z`. -/
def route11r87874 : Chain :=
  ⟨⟨103660482322, 208971104256⟩, 17,
    [⟨⟨64714728754, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨86286305035, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨76698937819, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r87874_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103660482322 208971104256 :=
  path (face J) hinv route11r87874 (by decide +kernel)

/-- Row (2,11), `t = 87907 + 177147z`: buyer `103699410706 + 208971104256z`. -/
def route11r87907 : Chain :=
  ⟨⟨103699410706, 208971104256⟩, 17,
    [⟨⟨20483834203, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨27311778964, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨1920359467, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨76727741140, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r87907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103699410706 208971104256 :=
  path (face J) hinv route11r87907 (by decide +kernel)

/-- Row (2,11), `t = 87994 + 177147z`: buyer `103802040082 + 208971104256z`. -/
def route11r87994 : Chain :=
  ⟨⟨103802040082, 208971104256⟩, 17,
    [⟨⟨57602757835, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨38401838578, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r87994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103802040082 208971104256 :=
  path (face J) hinv route11r87994 (by decide +kernel)

/-- Row (2,11), `t = 88045 + 177147z`: buyer `103862202130 + 208971104256z`. -/
def route11r88045 : Chain :=
  ⟨⟨103862202130, 208971104256⟩, 17,
    [⟨⟨21613553812, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨76848191371, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r88045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 103862202130 208971104256 :=
  path (face J) hinv route11r88045 (by decide +kernel)

/-- Row (2,11), `t = 88399 + 177147z`: buyer `104279797522 + 208971104256z`. -/
def route11r88399 : Chain :=
  ⟨⟨104279797522, 208971104256⟩, 17,
    [⟨⟨38578586203, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r88399_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104279797522 208971104256 :=
  path (face J) hinv route11r88399 (by decide +kernel)

/-- Row (2,11), `t = 88489 + 177147z`: buyer `104385965842 + 208971104256z`. -/
def route11r88489 : Chain :=
  ⟨⟨104385965842, 208971104256⟩, 17,
    [⟨⟨27492600043, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨86890192795, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨77235726907, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r88489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104385965842 208971104256 :=
  path (face J) hinv route11r88489 (by decide +kernel)

/-- Row (2,11), `t = 88575 + 177147z`: buyer `104487415570 + 208971104256z`. -/
def route11r88575 : Chain :=
  ⟨⟨104487415570, 208971104256⟩, 17,
    [⟨⟨65230979122, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨16307744788, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨19327697524, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r88575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104487415570 208971104256 :=
  path (face J) hinv route11r88575 (by decide +kernel)

/-- Row (2,11), `t = 88597 + 177147z`: buyer `104513367826 + 208971104256z`. -/
def route11r88597 : Chain :=
  ⟨⟨104513367826, 208971104256⟩, 17,
    [⟨⟨88183154098, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨65247181003, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨43498120114, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨38664996148, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨73403078635, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r88597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104513367826 208971104256 :=
  path (face J) hinv route11r88597 (by decide +kernel)

/-- Row (2,11), `t = 88617 + 177147z`: buyer `104536960786 + 208971104256z`. -/
def route11r88617 : Chain :=
  ⟨⟨104536960786, 208971104256⟩, 17,
    [⟨⟨38673724411, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24473216242, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r88617_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104536960786 208971104256 :=
  path (face J) hinv route11r88617 (by decide +kernel)

/-- Row (2,11), `t = 88765 + 177147z`: buyer `104711548690 + 208971104256z`. -/
def route11r88765 : Chain :=
  ⟨⟨104711548690, 208971104256⟩, 17,
    [⟨⟨82735050772, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨19369156843, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r88765_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104711548690 208971104256 :=
  path (face J) hinv route11r88765 (by decide +kernel)

/-- Row (2,11), `t = 88818 + 177147z`: buyer `104774070034 + 208971104256z`. -/
def route11r88818 : Chain :=
  ⟨⟨104774070034, 208971104256⟩, 17,
    [⟨⟨32704968043, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨38761443595, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12264363019, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨82784450395, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r88818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104774070034 208971104256 :=
  path (face J) hinv route11r88818 (by decide +kernel)

/-- Row (2,11), `t = 88945 + 177147z`: buyer `104923885330 + 208971104256z`. -/
def route11r88945 : Chain :=
  ⟨⟨104923885330, 208971104256⟩, 17,
    [⟨⟨55268548651, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨38816868187, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r88945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 104923885330 208971104256 :=
  path (face J) hinv route11r88945 (by decide +kernel)

/-- Row (2,11), `t = 89098 + 177147z`: buyer `105104371474 + 208971104256z`. -/
def route11r89098 : Chain :=
  ⟨⟨105104371474, 208971104256⟩, 17,
    [⟨⟨77767278994, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨54066034, 107495424⟩, false, 14, 14⟩,
     ⟨⟨43744094452, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r89098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105104371474 208971104256 :=
  path (face J) hinv route11r89098 (by decide +kernel)

/-- Row (2,11), `t = 89160 + 177147z`: buyer `105177509650 + 208971104256z`. -/
def route11r89160 : Chain :=
  ⟨⟨105177509650, 208971104256⟩, 17,
    [⟨⟨5471816788, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨4863837259, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨43774533748, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨77821394347, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r89160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105177509650 208971104256 :=
  path (face J) hinv route11r89160 (by decide +kernel)

/-- Row (2,11), `t = 89357 + 177147z`: buyer `105409900306 + 208971104256z`. -/
def route11r89357 : Chain :=
  ⟨⟨105409900306, 208971104256⟩, 17,
    [⟨⟨87742509067, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨13881139156, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨19498335355, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r89357_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105409900306 208971104256 :=
  path (face J) hinv route11r89357 (by decide +kernel)

/-- Row (2,11), `t = 89359 + 177147z`: buyer `105412259602 + 208971104256z`. -/
def route11r89359 : Chain :=
  ⟨⟨105412259602, 208971104256⟩, 17,
    [⟨⟨37017199531, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9749385883, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r89359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105412259602 208971104256 :=
  path (face J) hinv route11r89359 (by decide +kernel)

/-- Row (2,11), `t = 89394 + 177147z`: buyer `105453547282 + 208971104256z`. -/
def route11r89394 : Chain :=
  ⟨⟨105453547282, 208971104256⟩, 17,
    [⟨⟨19506409003, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨39012818068, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨914362939, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨16072786, 31850496⟩, true, 17, 17⟩,
     ⟨⟨19506409012, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r89394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105453547282 208971104256 :=
  path (face J) hinv route11r89394 (by decide +kernel)

/-- Row (2,11), `t = 89646 + 177147z`: buyer `105750818578 + 208971104256z`. -/
def route11r89646 : Chain :=
  ⟨⟨105750818578, 208971104256⟩, 17,
    [⟨⟨99029573083, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨29342095732, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨687705364, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨39122794324, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r89646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105750818578 208971104256 :=
  path (face J) hinv route11r89646 (by decide +kernel)

/-- Row (2,11), `t = 89706 + 177147z`: buyer `105821597458 + 208971104256z`. -/
def route11r89706 : Chain :=
  ⟨⟨105821597458, 208971104256⟩, 17,
    [⟨⟨55741417588, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨37160945074, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨39148978987, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨78297958315, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r89706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105821597458 208971104256 :=
  path (face J) hinv route11r89706 (by decide +kernel)

/-- Row (2,11), `t = 89818 + 177147z`: buyer `105953718034 + 208971104256z`. -/
def route11r89818 : Chain :=
  ⟨⟨105953718034, 208971104256⟩, 17,
    [⟨⟨39197857492, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨44097589810, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨78395715019, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r89818_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105953718034 208971104256 :=
  path (face J) hinv route11r89818 (by decide +kernel)

/-- Row (2,11), `t = 89831 + 177147z`: buyer `105969053458 + 208971104256z`. -/
def route11r89831 : Chain :=
  ⟨⟨105969053458, 208971104256⟩, 17,
    [⟨⟨94194714187, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨78407061787, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r89831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 105969053458 208971104256 :=
  path (face J) hinv route11r89831 (by decide +kernel)

/-- Row (2,11), `t = 90068 + 177147z`: buyer `106248630034 + 208971104256z`. -/
def route11r90068 : Chain :=
  ⟨⟨106248630034, 208971104256⟩, 17,
    [⟨⟨8854052500, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨14740110388, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨78613921972, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r90068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106248630034 208971104256 :=
  path (face J) hinv route11r90068 (by decide +kernel)

/-- Row (2,11), `t = 90154 + 177147z`: buyer `106350079762 + 208971104256z`. -/
def route11r90154 : Chain :=
  ⟨⟨106350079762, 208971104256⟩, 17,
    [⟨⟨78688985131, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨28009897588, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3938891851, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨29508369355, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨99590746843, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r90154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106350079762 208971104256 :=
  path (face J) hinv route11r90154 (by decide +kernel)

/-- Row (2,11), `t = 90160 + 177147z`: buyer `106357157650 + 208971104256z`. -/
def route11r90160 : Chain :=
  ⟨⟨106357157650, 208971104256⟩, 17,
    [⟨⟨99597374875, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨12449671858, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨78694222123, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r90160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106357157650 208971104256 :=
  path (face J) hinv route11r90160 (by decide +kernel)

/-- Row (2,11), `t = 90192 + 177147z`: buyer `106394906386 + 208971104256z`. -/
def route11r90192 : Chain :=
  ⟨⟨106394906386, 208971104256⟩, 17,
    [⟨⟨29520807220, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨59041614484, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨2460067156, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨39361076308, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r90192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106394906386 208971104256 :=
  path (face J) hinv route11r90192 (by decide +kernel)

/-- Row (2,11), `t = 90213 + 177147z`: buyer `106419678994 + 208971104256z`. -/
def route11r90213 : Chain :=
  ⟨⟨106419678994, 208971104256⟩, 17,
    [⟨⟨19685120491, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨49827961234, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨28028228212, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r90213_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106419678994 208971104256 :=
  path (face J) hinv route11r90213 (by decide +kernel)

/-- Row (2,11), `t = 90367 + 177147z`: buyer `106601344786 + 208971104256z`. -/
def route11r90367 : Chain :=
  ⟨⟨106601344786, 208971104256⟩, 17,
    [⟨⟨42114111499, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨28076074354, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨78874897483, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨59156173108, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r90367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106601344786 208971104256 :=
  path (face J) hinv route11r90367 (by decide +kernel)

/-- Row (2,11), `t = 90403 + 177147z`: buyer `106643812114 + 208971104256z`. -/
def route11r90403 : Chain :=
  ⟨⟨106643812114, 208971104256⟩, 17,
    [⟨⟨16644301714, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨19726579819, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r90403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106643812114 208971104256 :=
  path (face J) hinv route11r90403 (by decide +kernel)

/-- Row (2,11), `t = 90413 + 177147z`: buyer `106655608594 + 208971104256z`. -/
def route11r90413 : Chain :=
  ⟨⟨106655608594, 208971104256⟩, 17,
    [⟨⟨8887967380, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨39457523764, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨195071986, 382205952⟩, false, 19, 19⟩,
     ⟨⟨23701246354, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r90413_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106655608594 208971104256 :=
  path (face J) hinv route11r90413 (by decide +kernel)

/-- Row (2,11), `t = 90505 + 177147z`: buyer `106764136210 + 208971104256z`. -/
def route11r90505 : Chain :=
  ⟨⟨106764136210, 208971104256⟩, 17,
    [⟨⟨39497673835, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨878717170, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨39497673844, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨31633818130, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨56237898907, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r90505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106764136210 208971104256 :=
  path (face J) hinv route11r90505 (by decide +kernel)

/-- Row (2,11), `t = 90614 + 177147z`: buyer `106892717842 + 208971104256z`. -/
def route11r90614 : Chain :=
  ⟨⟨106892717842, 208971104256⟩, 17,
    [⟨⟨47507874580, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨9886310731, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨79090485940, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r90614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 106892717842 208971104256 :=
  path (face J) hinv route11r90614 (by decide +kernel)

/-- Row (2,11), `t = 90864 + 177147z`: buyer `107187629842 + 208971104256z`. -/
def route11r90864 : Chain :=
  ⟨⟨107187629842, 208971104256⟩, 17,
    [⟨⟨59481519634, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1045573588, 2038431744⟩, true, 23, 23⟩,
     ⟨⟨79308692884, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r90864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107187629842 208971104256 :=
  path (face J) hinv route11r90864 (by decide +kernel)

/-- Row (2,11), `t = 90949 + 177147z`: buyer `107287899922 + 208971104256z`. -/
def route11r90949 : Chain :=
  ⟨⟨107287899922, 208971104256⟩, 17,
    [⟨⟨90524165554, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨31789007380, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨19845720811, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25117240402, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r90949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107287899922 208971104256 :=
  path (face J) hinv route11r90949 (by decide +kernel)

/-- Row (2,11), `t = 91186 + 177147z`: buyer `107567476498 + 208971104256z`. -/
def route11r91186 : Chain :=
  ⟨⟨107567476498, 208971104256⟩, 17,
    [⟨⟨39794871700, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2798076916, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨22384615339, 43486543872⟩, false, 29, 29⟩], 17⟩

theorem row11r91186_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107567476498 208971104256 :=
  path (face J) hinv route11r91186 (by decide +kernel)

/-- Row (2,11), `t = 91551 + 177147z`: buyer `107998048018 + 208971104256z`. -/
def route11r91551 : Chain :=
  ⟨⟨107998048018, 208971104256⟩, 17,
    [⟨⟨39954162763, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨67422650068, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨101133974548, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r91551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 107998048018 208971104256 :=
  path (face J) hinv route11r91551 (by decide +kernel)

/-- Row (2,11), `t = 91671 + 177147z`: buyer `108139605778 + 208971104256z`. -/
def route11r91671 : Chain :=
  ⟨⟨108139605778, 208971104256⟩, 17,
    [⟨⟨80013064852, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨28481213044, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r91671_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108139605778 208971104256 :=
  path (face J) hinv route11r91671 (by decide +kernel)

/-- Row (2,11), `t = 91731 + 177147z`: buyer `108210384658 + 208971104256z`. -/
def route11r91731 : Chain :=
  ⟨⟨108210384658, 208971104256⟩, 17,
    [⟨⟨37999805842, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨45036806932, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨20016358642, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r91731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108210384658 208971104256 :=
  path (face J) hinv route11r91731 (by decide +kernel)

/-- Row (2,11), `t = 91801 + 177147z`: buyer `108292960018 + 208971104256z`. -/
def route11r91801 : Chain :=
  ⟨⟨108292960018, 208971104256⟩, 17,
    [⟨⟨40063266235, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨297100027, 573308928⟩, false, 18, 18⟩,
     ⟨⟨8450845138, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨10015816564, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r91801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108292960018 208971104256 :=
  path (face J) hinv route11r91801 (by decide +kernel)

/-- Row (2,11), `t = 92032 + 177147z`: buyer `108565458706 + 208971104256z`. -/
def route11r92032 : Chain :=
  ⟨⟨108565458706, 208971104256⟩, 17,
    [⟨⟨91602105778, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨50832661042, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨54282729394, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨30123058420, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨20082038932, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r92032_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108565458706 208971104256 :=
  path (face J) hinv route11r92032 (by decide +kernel)

/-- Row (2,11), `t = 92152 + 177147z`: buyer `108707016466 + 208971104256z`. -/
def route11r92152 : Chain :=
  ⟨⟨108707016466, 208971104256⟩, 17,
    [⟨⟨85891963627, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨19087103026, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨1413859483, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨40216447531, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r92152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108707016466 208971104256 :=
  path (face J) hinv route11r92152 (by decide +kernel)

/-- Row (2,11), `t = 92242 + 177147z`: buyer `108813184786 + 208971104256z`. -/
def route11r92242 : Chain :=
  ⟨⟨108813184786, 208971104256⟩, 17,
    [⟨⟨15095896786, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨40255724692, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨80511449563, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r92242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108813184786 208971104256 :=
  path (face J) hinv route11r92242 (by decide +kernel)

/-- Row (2,11), `t = 92347 + 177147z`: buyer `108937047826 + 208971104256z`. -/
def route11r92347 : Chain :=
  ⟨⟨108937047826, 208971104256⟩, 17,
    [⟨⟨102013293979, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨12751661746, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨66414898, 127401984⟩, true, 19, 19⟩,
     ⟨⟨10075387060, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r92347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108937047826 208971104256 :=
  path (face J) hinv route11r92347 (by decide +kernel)

/-- Row (2,11), `t = 92376 + 177147z`: buyer `108971257618 + 208971104256z`. -/
def route11r92376 : Chain :=
  ⟨⟨108971257618, 208971104256⟩, 17,
    [⟨⟨32287780018, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨30235653172, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨17007555412, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨40314204244, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r92376_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 108971257618 208971104256 :=
  path (face J) hinv route11r92376 (by decide +kernel)

/-- Row (2,11), `t = 92449 + 177147z`: buyer `109057371922 + 208971104256z`. -/
def route11r92449 : Chain :=
  ⟨⟨109057371922, 208971104256⟩, 17,
    [⟨⟨20173031218, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34041990196, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨57445858459, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r92449_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109057371922 208971104256 :=
  path (face J) hinv route11r92449 (by decide +kernel)

/-- Row (2,11), `t = 92479 + 177147z`: buyer `109092761362 + 208971104256z`. -/
def route11r92479 : Chain :=
  ⟨⟨109092761362, 208971104256⟩, 17,
    [⟨⟨14366124946, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨17026518475, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨2394354187, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨80718309748, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r92479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109092761362 208971104256 :=
  path (face J) hinv route11r92479 (by decide +kernel)

/-- Row (2,11), `t = 92788 + 177147z`: buyer `109457272594 + 208971104256z`. -/
def route11r92788 : Chain :=
  ⟨⟨109457272594, 208971104256⟩, 17,
    [⟨⟨45555757588, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨80988013531, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r92788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109457272594 208971104256 :=
  path (face J) hinv route11r92788 (by decide +kernel)

/-- Row (2,11), `t = 92821 + 177147z`: buyer `109496200978 + 208971104256z`. -/
def route11r92821 : Chain :=
  ⟨⟨109496200978, 208971104256⟩, 17,
    [⟨⟨40508408404, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨51268454452, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨91143918955, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r92821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109496200978 208971104256 :=
  path (face J) hinv route11r92821 (by decide +kernel)

/-- Row (2,11), `t = 92913 + 177147z`: buyer `109604728594 + 208971104256z`. -/
def route11r92913 : Chain :=
  ⟨⟨109604728594, 208971104256⟩, 17,
    [⟨⟨57734177995, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨4811181499, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨81097117003, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r92913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109604728594 208971104256 :=
  path (face J) hinv route11r92913 (by decide +kernel)

/-- Row (2,11), `t = 92994 + 177147z`: buyer `109700280082 + 208971104256z`. -/
def route11r92994 : Chain :=
  ⟨⟨109700280082, 208971104256⟩, 17,
    [⟨⟨52064781364, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨28892254834, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨507871666, 967458816⟩, true, 14, 14⟩,
     ⟨⟨10145977003, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨40583908027, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r92994_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109700280082 208971104256 :=
  path (face J) hinv route11r92994 (by decide +kernel)

/-- Row (2,11), `t = 93025 + 177147z`: buyer `109736849170 + 208971104256z`. -/
def route11r93025 : Chain :=
  ⟨⟨109736849170, 208971104256⟩, 17,
    [⟨⟨22836058219, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5074679602, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨81194873716, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r93025_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109736849170 208971104256 :=
  path (face J) hinv route11r93025 (by decide +kernel)

/-- Row (2,11), `t = 93124 + 177147z`: buyer `109853634322 + 208971104256z`. -/
def route11r93124 : Chain :=
  ⟨⟨109853634322, 208971104256⟩, 17,
    [⟨⟨86797933291, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨6429476539, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1428772564, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨20320320916, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r93124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109853634322 208971104256 :=
  path (face J) hinv route11r93124 (by decide +kernel)

/-- Row (2,11), `t = 93192 + 177147z`: buyer `109933850386 + 208971104256z`. -/
def route11r93192 : Chain :=
  ⟨⟨109933850386, 208971104256⟩, 17,
    [⟨⟨92756686258, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨40670317972, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2714416075, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨12868342795, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨86861313883, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r93192_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 109933850386 208971104256 :=
  path (face J) hinv route11r93192 (by decide +kernel)

/-- Row (2,11), `t = 93367 + 177147z`: buyer `110140288786 + 208971104256z`. -/
def route11r93367 : Chain :=
  ⟨⟨110140288786, 208971104256⟩, 17,
    [⟨⟨92930868658, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨51570030043, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨91680053419, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨81493380811, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r93367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110140288786 208971104256 :=
  path (face J) hinv route11r93367 (by decide +kernel)

/-- Row (2,11), `t = 93459 + 177147z`: buyer `110248816402 + 208971104256z`. -/
def route11r93459 : Chain :=
  ⟨⟨110248816402, 208971104256⟩, 17,
    [⟨⟨91770391090, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨31900699, 60466176⟩, true, 10, 10⟩,
     ⟨⟨81573680971, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r93459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110248816402 208971104256 :=
  path (face J) hinv route11r93459 (by decide +kernel)

/-- Row (2,11), `t = 93638 + 177147z`: buyer `110459973394 + 208971104256z`. -/
def route11r93638 : Chain :=
  ⟨⟨110459973394, 208971104256⟩, 17,
    [⟨⟨10216239643, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨91946156788, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r93638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110459973394 208971104256 :=
  path (face J) hinv route11r93638 (by decide +kernel)

/-- Row (2,11), `t = 93695 + 177147z`: buyer `110527213330 + 208971104256z`. -/
def route11r93695 : Chain :=
  ⟨⟨110527213330, 208971104256⟩, 17,
    [⟨⟨9210601108, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨18421202251, 34828517376⟩, false, 16, 16⟩,
     ⟨⟨92002126987, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨40889834164, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r93695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110527213330 208971104256 :=
  path (face J) hinv route11r93695 (by decide +kernel)

/-- Row (2,11), `t = 93732 + 177147z`: buyer `110570860306 + 208971104256z`. -/
def route11r93732 : Chain :=
  ⟨⟨110570860306, 208971104256⟩, 17,
    [⟨⟨40905981460, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨81811962955, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r93732_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110570860306 208971104256 :=
  path (face J) hinv route11r93732 (by decide +kernel)

/-- Row (2,11), `t = 93805 + 177147z`: buyer `110656974610 + 208971104256z`. -/
def route11r93805 : Chain :=
  ⟨⟨110656974610, 208971104256⟩, 17,
    [⟨⟨58288447531, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨1279307476, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1918961236, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨46055069650, 86973087744⟩, true, 30, 30⟩], 17⟩

theorem row11r93805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110656974610 208971104256 :=
  path (face J) hinv route11r93805 (by decide +kernel)

/-- Row (2,11), `t = 93907 + 177147z`: buyer `110777298706 + 208971104256z`. -/
def route11r93907 : Chain :=
  ⟨⟨110777298706, 208971104256⟩, 17,
    [⟨⟨81964707787, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨81964707796, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨32822903314, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨58351828123, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r93907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110777298706 208971104256 :=
  path (face J) hinv route11r93907 (by decide +kernel)

/-- Row (2,11), `t = 93949 + 177147z`: buyer `110826843922 + 208971104256z`. -/
def route11r93949 : Chain :=
  ⟨⟨110826843922, 208971104256⟩, 17,
    [⟨⟨103782979531, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨5765721076, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨20500341643, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r93949_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 110826843922 208971104256 :=
  path (face J) hinv route11r93949 (by decide +kernel)

/-- Row (2,11), `t = 94241 + 177147z`: buyer `111171301138 + 208971104256z`. -/
def route11r94241 : Chain :=
  ⟨⟨111171301138, 208971104256⟩, 17,
    [⟨⟨49409467156, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨92538261451, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨15423043636, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨41128116148, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r94241_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111171301138 208971104256 :=
  path (face J) hinv route11r94241 (by decide +kernel)

/-- Row (2,11), `t = 94246 + 177147z`: buyer `111177199378 + 208971104256z`. -/
def route11r94246 : Chain :=
  ⟨⟨111177199378, 208971104256⟩, 17,
    [⟨⟨82260596395, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨457519339, 859963392⟩, true, 17, 17⟩,
     ⟨⟨20565149131, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨11567896372, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨92543170987, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r94246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111177199378 208971104256 :=
  path (face J) hinv route11r94246 (by decide +kernel)

/-- Row (2,11), `t = 94267 + 177147z`: buyer `111201971986 + 208971104256z`. -/
def route11r94267 : Chain :=
  ⟨⟨111201971986, 208971104256⟩, 17,
    [⟨⟨93826663858, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨14643881083, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨41139462907, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r94267_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111201971986 208971104256 :=
  path (face J) hinv route11r94267 (by decide +kernel)

/-- Row (2,11), `t = 94341 + 177147z`: buyer `111289265938 + 208971104256z`. -/
def route11r94341 : Chain :=
  ⟨⟨111289265938, 208971104256⟩, 17,
    [⟨⟨10292939380, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨20585878795, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3859852267, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨34738670386, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨69477340843, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r94341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111289265938 208971104256 :=
  path (face J) hinv route11r94341 (by decide +kernel)

/-- Row (2,11), `t = 94344 + 177147z`: buyer `111292804882 + 208971104256z`. -/
def route11r94344 : Chain :=
  ⟨⟨111292804882, 208971104256⟩, 17,
    [⟨⟨93903304114, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨82346133547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨43967527858, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨29311685236, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r94344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111292804882 208971104256 :=
  path (face J) hinv route11r94344 (by decide +kernel)

/-- Row (2,11), `t = 94367 + 177147z`: buyer `111319936786 + 208971104256z`. -/
def route11r94367 : Chain :=
  ⟨⟨111319936786, 208971104256⟩, 17,
    [⟨⟨49475527444, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨41183104276, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨82366208596, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r94367_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111319936786 208971104256 :=
  path (face J) hinv route11r94367 (by decide +kernel)

/-- Row (2,11), `t = 94452 + 177147z`: buyer `111420206866 + 208971104256z`. -/
def route11r94452 : Chain :=
  ⟨⟨111420206866, 208971104256⟩, 17,
    [⟨⟨94010799538, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨69559086610, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨20610099739, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r94452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111420206866 208971104256 :=
  path (face J) hinv route11r94452 (by decide +kernel)

/-- Row (2,11), `t = 94489 + 177147z`: buyer `111463853842 + 208971104256z`. -/
def route11r94489 : Chain :=
  ⟨⟨111463853842, 208971104256⟩, 17,
    [⟨⟨94047626674, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨92781780274, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨39142313650, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1834795954, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨20618173396, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r94489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111463853842 208971104256 :=
  path (face J) hinv route11r94489 (by decide +kernel)

/-- Row (2,11), `t = 94663 + 177147z`: buyer `111669112594 + 208971104256z`. -/
def route11r94663 : Chain :=
  ⟨⟨111669112594, 208971104256⟩, 17,
    [⟨⟨23238159067, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨5234489650, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨41312282770, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨82624565620, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r94663_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111669112594 208971104256 :=
  path (face J) hinv route11r94663 (by decide +kernel)

/-- Row (2,11), `t = 94727 + 177147z`: buyer `111744610066 + 208971104256z`. -/
def route11r94727 : Chain :=
  ⟨⟨111744610066, 208971104256⟩, 17,
    [⟨⟨49664271124, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨16554757042, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨16554757051, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨41340213298, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r94727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111744610066 208971104256 :=
  path (face J) hinv route11r94727 (by decide +kernel)

/-- Row (2,11), `t = 94867 + 177147z`: buyer `111909760786 + 208971104256z`. -/
def route11r94867 : Chain :=
  ⟨⟨111909760786, 208971104256⟩, 17,
    [⟨⟨62101966834, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨82802622475, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨82802622484, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r94867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 111909760786 208971104256 :=
  path (face J) hinv route11r94867 (by decide +kernel)

/-- Row (2,11), `t = 95011 + 177147z`: buyer `112079630098 + 208971104256z`. -/
def route11r95011 : Chain :=
  ⟨⟨112079630098, 208971104256⟩, 17,
    [⟨⟨31098116116, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6559759099, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨15549058603, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨41464154836, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨78717106459, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r95011_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112079630098 208971104256 :=
  path (face J) hinv route11r95011 (by decide +kernel)

/-- Row (2,11), `t = 95035 + 177147z`: buyer `112107941650 + 208971104256z`. -/
def route11r95035 : Chain :=
  ⟨⟨112107941650, 208971104256⟩, 17,
    [⟨⟨22144778587, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨23329478674, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨41474628820, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20737314388, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r95035_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112107941650 208971104256 :=
  path (face J) hinv route11r95035 (by decide +kernel)

/-- Row (2,11), `t = 95110 + 177147z`: buyer `112196415250 + 208971104256z`. -/
def route11r95110 : Chain :=
  ⟨⟨112196415250, 208971104256⟩, 17,
    [⟨⟨39399564187, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨5259206962, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨105065504434, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨83014719634, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r95110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112196415250 208971104256 :=
  path (face J) hinv route11r95110 (by decide +kernel)

/-- Row (2,11), `t = 95163 + 177147z`: buyer `112258936594 + 208971104256z`. -/
def route11r95163 : Chain :=
  ⟨⟨112258936594, 208971104256⟩, 17,
    [⟨⟨70082701426, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1642563316, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨83060979508, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r95163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112258936594 208971104256 :=
  path (face J) hinv route11r95163 (by decide +kernel)

/-- Row (2,11), `t = 95199 + 177147z`: buyer `112301403922 + 208971104256z`. -/
def route11r95199 : Chain :=
  ⟨⟨112301403922, 208971104256⟩, 17,
    [⟨⟨31159650475, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨2772874171, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨83092401307, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r95199_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112301403922 208971104256 :=
  path (face J) hinv route11r95199 (by decide +kernel)

/-- Row (2,11), `t = 95359 + 177147z`: buyer `112490147602 + 208971104256z`. -/
def route11r95359 : Chain :=
  ⟨⟨112490147602, 208971104256⟩, 17,
    [⟨⟨22220276059, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨10404006715, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨79005425428, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨41616026875, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r95359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112490147602 208971104256 :=
  path (face J) hinv route11r95359 (by decide +kernel)

/-- Row (2,11), `t = 95397 + 177147z`: buyer `112534974226 + 208971104256z`. -/
def route11r95397 : Chain :=
  ⟨⟨112534974226, 208971104256⟩, 17,
    [⟨⟨83265221179, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨11114565355, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨52691272795, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r95397_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 112534974226 208971104256 :=
  path (face J) hinv route11r95397 (by decide +kernel)

/-- Row (2,11), `t = 95959 + 177147z`: buyer `113197936402 + 208971104256z`. -/
def route11r95959 : Chain :=
  ⟨⟨113197936402, 208971104256⟩, 17,
    [⟨⟨79502528683, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨5306153266, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨15704203186, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨83755750420, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r95959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113197936402 208971104256 :=
  path (face J) hinv route11r95959 (by decide +kernel)

/-- Row (2,11), `t = 96045 + 177147z`: buyer `113299386130 + 208971104256z`. -/
def route11r96045 : Chain :=
  ⟨⟨113299386130, 208971104256⟩, 17,
    [⟨⟨83830813579, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨35366124475, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨29840167540, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r96045_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113299386130 208971104256 :=
  path (face J) hinv route11r96045 (by decide +kernel)

/-- Row (2,11), `t = 96046 + 177147z`: buyer `113300565778 + 208971104256z`. -/
def route11r96046 : Chain :=
  ⟨⟨113300565778, 208971104256⟩, 17,
    [⟨⟨53773510708, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨70732985428, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨35366493106, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨41915843218, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r96046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113300565778 208971104256 :=
  path (face J) hinv route11r96046 (by decide +kernel)

/-- Row (2,11), `t = 96190 + 177147z`: buyer `113470435090 + 208971104256z`. -/
def route11r96190 : Chain :=
  ⟨⟨113470435090, 208971104256⟩, 17,
    [⟨⟨83957373595, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10494671698, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨2951626420, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨62968030228, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r96190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113470435090 208971104256 :=
  path (face J) hinv route11r96190 (by decide +kernel)

/-- Row (2,11), `t = 96379 + 177147z`: buyer `113693388562 + 208971104256z`. -/
def route11r96379 : Chain :=
  ⟨⟨113693388562, 208971104256⟩, 17,
    [⟨⟨9981312571, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨33686929963, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨84122338123, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨42061169044, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r96379_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113693388562 208971104256 :=
  path (face J) hinv route11r96379 (by decide +kernel)

/-- Row (2,11), `t = 96393 + 177147z`: buyer `113709903634 + 208971104256z`. -/
def route11r96393 : Chain :=
  ⟨⟨113709903634, 208971104256⟩, 17,
    [⟨⟨94651377355, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨89844862132, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨84134557675, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r96393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113709903634 208971104256 :=
  path (face J) hinv route11r96393 (by decide +kernel)

/-- Row (2,11), `t = 96428 + 177147z`: buyer `113751191314 + 208971104256z`. -/
def route11r96428 : Chain :=
  ⟨⟨113751191314, 208971104256⟩, 17,
    [⟨⟨101112170059, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨42082553323, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r96428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113751191314 208971104256 :=
  path (face J) hinv route11r96428 (by decide +kernel)

/-- Row (2,11), `t = 96564 + 177147z`: buyer `113911623442 + 208971104256z`. -/
def route11r96564 : Chain :=
  ⟨⟨113911623442, 208971104256⟩, 17,
    [⟨⟨106671698587, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨60002830450, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨84283811227, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r96564_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113911623442 208971104256 :=
  path (face J) hinv route11r96564 (by decide +kernel)

/-- Row (2,11), `t = 96580 + 177147z`: buyer `113930497810 + 208971104256z`. -/
def route11r96580 : Chain :=
  ⟨⟨113930497810, 208971104256⟩, 17,
    [⟨⟨40008514987, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨5268611026, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨7501596562, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨33757184530, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨60012772507, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r96580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 113930497810 208971104256 :=
  path (face J) hinv route11r96580 (by decide +kernel)

/-- Row (2,11), `t = 96645 + 177147z`: buyer `114007174930 + 208971104256z`. -/
def route11r96645 : Chain :=
  ⟨⟨114007174930, 208971104256⟩, 17,
    [⟨⟨10008860347, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨21088627570, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1482794155, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨17793529867, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨63265882708, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r96645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114007174930 208971104256 :=
  path (face J) hinv route11r96645 (by decide +kernel)

/-- Row (2,11), `t = 96792 + 177147z`: buyer `114180583186 + 208971104256z`. -/
def route11r96792 : Chain :=
  ⟨⟨114180583186, 208971104256⟩, 17,
    [⟨⟨106923563947, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨20048168242, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨10560351988, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨95043167956, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r96792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114180583186 208971104256 :=
  path (face J) hinv route11r96792 (by decide +kernel)

/-- Row (2,11), `t = 96939 + 177147z`: buyer `114353991442 + 208971104256z`. -/
def route11r96939 : Chain :=
  ⟨⟨114353991442, 208971104256⟩, 17,
    [⟨⟨33882664114, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨71390633842, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨3346435963, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨84611121643, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r96939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114353991442 208971104256 :=
  path (face J) hinv route11r96939 (by decide +kernel)

/-- Row (2,11), `t = 97065 + 177147z`: buyer `114502627090 + 208971104256z`. -/
def route11r97065 : Chain :=
  ⟨⟨114502627090, 208971104256⟩, 17,
    [⟨⟨107225139547, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨5367310642, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨30157070482, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨21180274219, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨95311235188, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r97065_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114502627090 208971104256 :=
  path (face J) hinv route11r97065 (by decide +kernel)

/-- Row (2,11), `t = 97170 + 177147z`: buyer `114626490130 + 208971104256z`. -/
def route11r97170 : Chain :=
  ⟨⟨114626490130, 208971104256⟩, 17,
    [⟨⟨84812744818, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨22642269652, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨47707168978, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨53670565108, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r97170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114626490130 208971104256 :=
  path (face J) hinv route11r97170 (by decide +kernel)

/-- Row (2,11), `t = 97189 + 177147z`: buyer `114648903442 + 208971104256z`. -/
def route11r97189 : Chain :=
  ⟨⟨114648903442, 208971104256⟩, 17,
    [⟨⟨90586787860, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨107362119124, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨1258149835, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨84829328587, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r97189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 114648903442 208971104256 :=
  path (face J) hinv route11r97189 (by decide +kernel)

/-- Row (2,11), `t = 97581 + 177147z`: buyer `115111325458 + 208971104256z`. -/
def route11r97581 : Chain :=
  ⟨⟨115111325458, 208971104256⟩, 17,
    [⟨⟨85171477051, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨26948787634, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨53897575339, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r97581_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115111325458 208971104256 :=
  path (face J) hinv route11r97581 (by decide +kernel)

/-- Row (2,11), `t = 97620 + 177147z`: buyer `115157331730 + 208971104256z`. -/
def route11r97620 : Chain :=
  ⟨⟨115157331730, 208971104256⟩, 17,
    [⟨⟨53919116434, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨6739889554, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨7988016907, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨85205517364, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r97620_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115157331730 208971104256 :=
  path (face J) hinv route11r97620 (by decide +kernel)

/-- Row (2,11), `t = 97647 + 177147z`: buyer `115189182226 + 208971104256z`. -/
def route11r97647 : Chain :=
  ⟨⟨115189182226, 208971104256⟩, 17,
    [⟨⟨60675783211, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨85229083819, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨80901044308, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨91013674843, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r97647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115189182226 208971104256 :=
  path (face J) hinv route11r97647 (by decide +kernel)

/-- Row (2,11), `t = 97658 + 177147z`: buyer `115202158354 + 208971104256z`. -/
def route11r97658 : Chain :=
  ⟨⟨115202158354, 208971104256⟩, 17,
    [⟨⟨31964506795, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨42619342411, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨85238684875, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨665927218, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨25600479634, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r97658_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115202158354 208971104256 :=
  path (face J) hinv route11r97658 (by decide +kernel)

/-- Row (2,11), `t = 97746 + 177147z`: buyer `115305967378 + 208971104256z`. -/
def route11r97746 : Chain :=
  ⟨⟨115305967378, 208971104256⟩, 17,
    [⟨⟨85315493620, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨85315493611, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨30368649844, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r97746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115305967378 208971104256 :=
  path (face J) hinv route11r97746 (by decide +kernel)

/-- Row (2,11), `t = 97827 + 177147z`: buyer `115401518866 + 208971104256z`. -/
def route11r97827 : Chain :=
  ⟨⟨115401518866, 208971104256⟩, 17,
    [⟨⟨42693096340, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨48029733460, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨96059466802, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r97827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115401518866 208971104256 :=
  path (face J) hinv route11r97827 (by decide +kernel)

/-- Row (2,11), `t = 97918 + 177147z`: buyer `115508866834 + 208971104256z`. -/
def route11r97918 : Chain :=
  ⟨⟨115508866834, 208971104256⟩, 17,
    [⟨⟨30422088370, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨48074411314, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨21366405010, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r97918_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115508866834 208971104256 :=
  path (face J) hinv route11r97918 (by decide +kernel)

/-- Row (2,11), `t = 98074 + 177147z`: buyer `115692891922 + 208971104256z`. -/
def route11r98074 : Chain :=
  ⟨⟨115692891922, 208971104256⟩, 17,
    [⟨⟨97615877554, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨85601781163, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨48151001899, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨81254815723, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r98074_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115692891922 208971104256 :=
  path (face J) hinv route11r98074 (by decide +kernel)

/-- Row (2,11), `t = 98133 + 177147z`: buyer `115762491154 + 208971104256z`. -/
def route11r98133 : Chain :=
  ⟨⟨115762491154, 208971104256⟩, 17,
    [⟨⟨13550616244, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨21413319499, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨91466659675, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r98133_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115762491154 208971104256 :=
  path (face J) hinv route11r98133 (by decide +kernel)

/-- Row (2,11), `t = 98232 + 177147z`: buyer `115879276306 + 208971104256z`. -/
def route11r98232 : Chain :=
  ⟨⟨115879276306, 208971104256⟩, 17,
    [⟨⟨42869843956, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16076191483, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨30519644788, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r98232_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115879276306 208971104256 :=
  path (face J) hinv route11r98232 (by decide +kernel)

/-- Row (2,11), `t = 98308 + 177147z`: buyer `115968929554 + 208971104256z`. -/
def route11r98308 : Chain :=
  ⟨⟨115968929554, 208971104256⟩, 17,
    [⟨⟨97848784306, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21451505716, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2681438194, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨36199415899, 65229815808⟩, true, 28, 28⟩], 17⟩

theorem row11r98308_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 115968929554 208971104256 :=
  path (face J) hinv route11r98308 (by decide +kernel)

/-- Row (2,11), `t = 98429 + 177147z`: buyer `116111666962 + 208971104256z`. -/
def route11r98429 : Chain :=
  ⟨⟨116111666962, 208971104256⟩, 17,
    [⟨⟨30580850548, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6040661842, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨58055833522, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨85911635035, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r98429_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116111666962 208971104256 :=
  path (face J) hinv route11r98429 (by decide +kernel)

/-- Row (2,11), `t = 98464 + 177147z`: buyer `116152954642 + 208971104256z`. -/
def route11r98464 : Chain :=
  ⟨⟨116152954642, 208971104256⟩, 17,
    [⟨⟨27192644146, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨6798161035, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨755351227, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨21485546002, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r98464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116152954642 208971104256 :=
  path (face J) hinv route11r98464 (by decide +kernel)

/-- Row (2,11), `t = 98566 + 177147z`: buyer `116273278738 + 208971104256z`. -/
def route11r98566 : Chain :=
  ⟨⟨116273278738, 208971104256⟩, 17,
    [⟨⟨10207804987, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨18147208852, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨5376950740, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨43015606219, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r98566_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116273278738 208971104256 :=
  path (face J) hinv route11r98566 (by decide +kernel)

/-- Row (2,11), `t = 98718 + 177147z`: buyer `116452585234 + 208971104256z`. -/
def route11r98718 : Chain :=
  ⟨⟨116452585234, 208971104256⟩, 17,
    [⟨⟨43081941115, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨43081941106, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨539132338, 967458816⟩, false, 14, 14⟩,
     ⟨⟨72700775659, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r98718_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116452585234 208971104256 :=
  path (face J) hinv route11r98718 (by decide +kernel)

/-- Row (2,11), `t = 98737 + 177147z`: buyer `116474998546 + 208971104256z`. -/
def route11r98737 : Chain :=
  ⟨⟨116474998546, 208971104256⟩, 17,
    [⟨⟨98275780018, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨15338271412, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20451028555, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨21545116498, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r98737_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116474998546 208971104256 :=
  path (face J) hinv route11r98737 (by decide +kernel)

/-- Row (2,11), `t = 98827 + 177147z`: buyer `116581166866 + 208971104256z`. -/
def route11r98827 : Chain :=
  ⟨⟨116581166866, 208971104256⟩, 17,
    [⟨⟨55330514740, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨81878679604, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨64694265355, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨86259020491, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r98827_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116581166866 208971104256 :=
  path (face J) hinv route11r98827 (by decide +kernel)

/-- Row (2,11), `t = 98854 + 177147z`: buyer `116613017362 + 208971104256z`. -/
def route11r98854 : Chain :=
  ⟨⟨116613017362, 208971104256⟩, 17,
    [⟨⟨98392233394, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21570646708, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨64711940491, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨32355970066, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r98854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116613017362 208971104256 :=
  path (face J) hinv route11r98854 (by decide +kernel)

/-- Row (2,11), `t = 98865 + 177147z`: buyer `116625993490 + 208971104256z`. -/
def route11r98865 : Chain :=
  ⟨⟨116625993490, 208971104256⟩, 17,
    [⟨⟨98403182002, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨43146093970, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨59992795, 107495424⟩, true, 14, 14⟩,
     ⟨⟨20477540692, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨20477540683, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨54606775186, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r98865_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116625993490 208971104256 :=
  path (face J) hinv route11r98865 (by decide +kernel)

/-- Row (2,11), `t = 98916 + 177147z`: buyer `116686155538 + 208971104256z`. -/
def route11r98916 : Chain :=
  ⟨⟨116686155538, 208971104256⟩, 17,
    [⟨⟨98453943730, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨86336702155, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨12141098740, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨86336702164, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r98916_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116686155538 208971104256 :=
  path (face J) hinv route11r98916 (by decide +kernel)

/-- Row (2,11), `t = 98939 + 177147z`: buyer `116713287442 + 208971104256z`. -/
def route11r98939 : Chain :=
  ⟨⟨116713287442, 208971104256⟩, 17,
    [⟨⟨51872572180, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨20492868052, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨86356777204, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r98939_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116713287442 208971104256 :=
  path (face J) hinv route11r98939 (by decide +kernel)

/-- Row (2,11), `t = 99182 + 177147z`: buyer `116999941906 + 208971104256z`. -/
def route11r99182 : Chain :=
  ⟨⟨116999941906, 208971104256⟩, 17,
    [⟨⟨41086399339, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨4565155483, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨86568874354, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r99182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 116999941906 208971104256 :=
  path (face J) hinv route11r99182 (by decide +kernel)

/-- Row (2,11), `t = 99393 + 177147z`: buyer `117248847634 + 208971104256z`. -/
def route11r99393 : Chain :=
  ⟨⟨117248847634, 208971104256⟩, 17,
    [⟨⟨97597171099, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨36598939156, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨21688260274, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨73197878356, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨32532390379, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r99393_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117248847634 208971104256 :=
  path (face J) hinv route11r99393 (by decide +kernel)

/-- Row (2,11), `t = 99431 + 177147z`: buyer `117293674258 + 208971104256z`. -/
def route11r99431 : Chain :=
  ⟨⟨117293674258, 208971104256⟩, 17,
    [⟨⟨9774472852, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨43393104235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨26065260946, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r99431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117293674258 208971104256 :=
  path (face J) hinv route11r99431 (by decide +kernel)

/-- Row (2,11), `t = 99440 + 177147z`: buyer `117304291090 + 208971104256z`. -/
def route11r99440 : Chain :=
  ⟨⟨117304291090, 208971104256⟩, 17,
    [⟨⟨9775357588, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨86794064011, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨104270481172, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨13731092011, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨26067620242, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r99440_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117304291090 208971104256 :=
  path (face J) hinv route11r99440 (by decide +kernel)

/-- Row (2,11), `t = 99552 + 177147z`: buyer `117436411666 + 208971104256z`. -/
def route11r99552 : Chain :=
  ⟨⟨117436411666, 208971104256⟩, 17,
    [⟨⟨61859509003, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨73314973675, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨43445910322, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10861477579, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨27493115122, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r99552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117436411666 208971104256 :=
  path (face J) hinv route11r99552 (by decide +kernel)

/-- Row (2,11), `t = 99609 + 177147z`: buyer `117503651602 + 208971104256z`. -/
def route11r99609 : Chain :=
  ⟨⟨117503651602, 208971104256⟩, 17,
    [⟨⟨41263285042, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨15473731915, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨43470785908, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r99609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117503651602 208971104256 :=
  path (face J) hinv route11r99609 (by decide +kernel)

/-- Row (2,11), `t = 99794 + 177147z`: buyer `117721886482 + 208971104256z`. -/
def route11r99794 : Chain :=
  ⟨⟨117721886482, 208971104256⟩, 17,
    [⟨⟨87103044955, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r99794_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 117721886482 208971104256 :=
  path (face J) hinv route11r99794 (by decide +kernel)

/-- Row (2,11), `t = 100095 + 177147z`: buyer `118076960530 + 208971104256z`. -/
def route11r100095 : Chain :=
  ⟨⟨118076960530, 208971104256⟩, 17,
    [⟨⟨27643074427, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨26239324555, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨27643074418, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨43682883058, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r100095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118076960530 208971104256 :=
  path (face J) hinv route11r100095 (by decide +kernel)

/-- Row (2,11), `t = 100204 + 177147z`: buyer `118205542162 + 208971104256z`. -/
def route11r100204 : Chain :=
  ⟨⟨118205542162, 208971104256⟩, 17,
    [⟨⟨99735926194, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨27673176763, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨683288308, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨6149594836, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨43730452171, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r100204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118205542162 208971104256 :=
  path (face J) hinv route11r100204 (by decide +kernel)

/-- Row (2,11), `t = 100225 + 177147z`: buyer `118230314770 + 208971104256z`. -/
def route11r100225 : Chain :=
  ⟨⟨118230314770, 208971104256⟩, 17,
    [⟨⟨41518464427, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨973089010, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨1729936018, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨87479233714, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨62277696667, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r100225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118230314770 208971104256 :=
  path (face J) hinv route11r100225 (by decide +kernel)

/-- Row (2,11), `t = 100414 + 177147z`: buyer `118453268242 + 208971104256z`. -/
def route11r100414 : Chain :=
  ⟨⟨118453268242, 208971104256⟩, 17,
    [⟨⟨65733148603, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨365596507, 644972544⟩, false, 15, 15⟩,
     ⟨⟨5477762386, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r100414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118453268242 208971104256 :=
  path (face J) hinv route11r100414 (by decide +kernel)

/-- Row (2,11), `t = 100501 + 177147z`: buyer `118555897618 + 208971104256z`. -/
def route11r100501 : Chain :=
  ⟨⟨118555897618, 208971104256⟩, 17,
    [⟨⟨20816399026, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨87720134194, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r100501_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118555897618 208971104256 :=
  path (face J) hinv route11r100501 (by decide +kernel)

/-- Row (2,11), `t = 100590 + 177147z`: buyer `118660886290 + 208971104256z`. -/
def route11r100590 : Chain :=
  ⟨⟨118660886290, 208971104256⟩, 17,
    [⟨⟨5859796852, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨3086641963, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨87797815867, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r100590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118660886290 208971104256 :=
  path (face J) hinv route11r100590 (by decide +kernel)

/-- Row (2,11), `t = 100774 + 177147z`: buyer `118877941522 + 208971104256z`. -/
def route11r100774 : Chain :=
  ⟨⟨118877941522, 208971104256⟩, 17,
    [⟨⟨23482062523, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21989604043, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨87958416178, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r100774_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 118877941522 208971104256 :=
  path (face J) hinv route11r100774 (by decide +kernel)

/-- Row (2,11), `t = 100927 + 177147z`: buyer `119058427666 + 208971104256z`. -/
def route11r100927 : Chain :=
  ⟨⟨119058427666, 208971104256⟩, 17,
    [⟨⟨88091958772, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨111491385355, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨12387931723, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨688218418, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨37163795131, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r100927_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119058427666 208971104256 :=
  path (face J) hinv route11r100927 (by decide +kernel)

/-- Row (2,11), `t = 101023 + 177147z`: buyer `119171673874 + 208971104256z`. -/
def route11r101023 : Chain :=
  ⟨⟨119171673874, 208971104256⟩, 17,
    [⟨⟨41849037739, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨9299786059, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨9299786203, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨44087875147, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r101023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119171673874 208971104256 :=
  path (face J) hinv route11r101023 (by decide +kernel)

/-- Row (2,11), `t = 101046 + 177147z`: buyer `119198805778 + 208971104256z`. -/
def route11r101046 : Chain :=
  ⟨⟨119198805778, 208971104256⟩, 17,
    [⟨⟨83717131051, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨5587444018, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨74415227572, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨111622840084, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨44097912667, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r101046_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119198805778 208971104256 :=
  path (face J) hinv route11r101046 (by decide +kernel)

/-- Row (2,11), `t = 101089 + 177147z`: buyer `119249530642 + 208971104256z`. -/
def route11r101089 : Chain :=
  ⟨⟨119249530642, 208971104256⟩, 17,
    [⟨⟨44116678450, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11029169611, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨2757292363, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨111670342363, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r101089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119249530642 208971104256 :=
  path (face J) hinv route11r101089 (by decide +kernel)

/-- Row (2,11), `t = 101136 + 177147z`: buyer `119304974098 + 208971104256z`. -/
def route11r101136 : Chain :=
  ⟨⟨119304974098, 208971104256⟩, 17,
    [⟨⟨11783207314, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨88274379835, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r101136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119304974098 208971104256 :=
  path (face J) hinv route11r101136 (by decide +kernel)

/-- Row (2,11), `t = 101458 + 177147z`: buyer `119684820754 + 208971104256z`. -/
def route11r101458 : Chain :=
  ⟨⟨119684820754, 208971104256⟩, 17,
    [⟨⟨70924338226, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨16604142994, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨17731084564, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨22138857595, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r101458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119684820754 208971104256 :=
  path (face J) hinv route11r101458 (by decide +kernel)

/-- Row (2,11), `t = 101495 + 177147z`: buyer `119728467730 + 208971104256z`. -/
def route11r101495 : Chain :=
  ⟨⟨119728467730, 208971104256⟩, 17,
    [⟨⟨53212652308, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨44293862548, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨22146931252, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r101495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119728467730 208971104256 :=
  path (face J) hinv route11r101495 (by decide +kernel)

/-- Row (2,11), `t = 101590 + 177147z`: buyer `119840534290 + 208971104256z`. -/
def route11r101590 : Chain :=
  ⟨⟨119840534290, 208971104256⟩, 17,
    [⟨⟨94688817211, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨88670643643, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r101590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119840534290 208971104256 :=
  path (face J) hinv route11r101590 (by decide +kernel)

/-- Row (2,11), `t = 101593 + 177147z`: buyer `119844073234 + 208971104256z`. -/
def route11r101593 : Chain :=
  ⟨⟨119844073234, 208971104256⟩, 17,
    [⟨⟨71018710066, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨876774187, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨17754677524, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨88673262130, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r101593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119844073234 208971104256 :=
  path (face J) hinv route11r101593 (by decide +kernel)

/-- Row (2,11), `t = 101644 + 177147z`: buyer `119904235282 + 208971104256z`. -/
def route11r101644 : Chain :=
  ⟨⟨119904235282, 208971104256⟩, 17,
    [⟨⟨84212576731, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨49903749172, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨123358267, 214990848⟩, false, 15, 15⟩,
     ⟨⟨37427812075, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨11089722043, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r101644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 119904235282 208971104256 :=
  path (face J) hinv route11r101644 (by decide +kernel)

/-- Row (2,11), `t = 101866 + 177147z`: buyer `120166117138 + 208971104256z`. -/
def route11r101866 : Chain :=
  ⟨⟨120166117138, 208971104256⟩, 17,
    [⟨⟨16670914516, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨88911544114, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r101866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120166117138 208971104256 :=
  path (face J) hinv route11r101866 (by decide +kernel)

/-- Row (2,11), `t = 101896 + 177147z`: buyer `120201506578 + 208971104256z`. -/
def route11r101896 : Chain :=
  ⟨⟨120201506578, 208971104256⟩, 17,
    [⟨⟨101420021170, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨15829004980, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨88937728948, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r101896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120201506578 208971104256 :=
  path (face J) hinv route11r101896 (by decide +kernel)

/-- Row (2,11), `t = 101958 + 177147z`: buyer `120274644754 + 208971104256z`. -/
def route11r101958 : Chain :=
  ⟨⟨120274644754, 208971104256⟩, 17,
    [⟨⟨50057912404, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨44495922187, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨26727698836, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨22247961067, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r101958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120274644754 208971104256 :=
  path (face J) hinv route11r101958 (by decide +kernel)

/-- Row (2,11), `t = 102115 + 177147z`: buyer `120459849490 + 208971104256z`. -/
def route11r102115 : Chain :=
  ⟨⟨120459849490, 208971104256⟩, 17,
    [⟨⟨101637998002, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨56401868251, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨23794538194, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨89128878283, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨44564439115, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r102115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120459849490 208971104256 :=
  path (face J) hinv route11r102115 (by decide +kernel)

/-- Row (2,11), `t = 102139 + 177147z`: buyer `120488161042 + 208971104256z`. -/
def route11r102139 : Chain :=
  ⟨⟨120488161042, 208971104256⟩, 17,
    [⟨⟨101661885874, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨15866753716, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨89149826098, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r102139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120488161042 208971104256 :=
  path (face J) hinv route11r102139 (by decide +kernel)

/-- Row (2,11), `t = 102238 + 177147z`: buyer `120604946194 + 208971104256z`. -/
def route11r102238 : Chain :=
  ⟨⟨120604946194, 208971104256⟩, 17,
    [⟨⟨44618118004, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨89236236043, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r102238_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120604946194 208971104256 :=
  path (face J) hinv route11r102238 (by decide +kernel)

/-- Row (2,11), `t = 102319 + 177147z`: buyer `120700497682 + 208971104256z`. -/
def route11r102319 : Chain :=
  ⟨⟨120700497682, 208971104256⟩, 17,
    [⟨⟨95368294459, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨44653467547, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r102319_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120700497682 208971104256 :=
  path (face J) hinv route11r102319 (by decide +kernel)

/-- Row (2,11), `t = 102426 + 177147z`: buyer `120826720018 + 208971104256z`. -/
def route11r102426 : Chain :=
  ⟨⟨120826720018, 208971104256⟩, 17,
    [⟨⟨89400327643, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2237531851, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨26850382219, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨56573644843, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨95468025691, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r102426_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120826720018 208971104256 :=
  path (face J) hinv route11r102426 (by decide +kernel)

/-- Row (2,11), `t = 102442 + 177147z`: buyer `120845594386 + 208971104256z`. -/
def route11r102442 : Chain :=
  ⟨⟨120845594386, 208971104256⟩, 17,
    [⟨⟨84873723355, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨16765179922, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨89414292916, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r102442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120845594386 208971104256 :=
  path (face J) hinv route11r102442 (by decide +kernel)

/-- Row (2,11), `t = 102478 + 177147z`: buyer `120888061714 + 208971104256z`. -/
def route11r102478 : Chain :=
  ⟨⟨120888061714, 208971104256⟩, 17,
    [⟨⟨35818684939, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2984890411, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨11939561650, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨89445714715, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r102478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120888061714 208971104256 :=
  path (face J) hinv route11r102478 (by decide +kernel)

/-- Row (2,11), `t = 102504 + 177147z`: buyer `120918732562 + 208971104256z`. -/
def route11r102504 : Chain :=
  ⟨⟨120918732562, 208971104256⟩, 17,
    [⟨⟨84925090603, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨18872242354, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨25162989787, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨18872242363, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨22367102059, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r102504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120918732562 208971104256 :=
  path (face J) hinv route11r102504 (by decide +kernel)

/-- Row (2,11), `t = 102552 + 177147z`: buyer `120975355666 + 208971104256z`. -/
def route11r102552 : Chain :=
  ⟨⟨120975355666, 208971104256⟩, 17,
    [⟨⟨102072956338, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨11188787995, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r102552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 120975355666 208971104256 :=
  path (face J) hinv route11r102552 (by decide +kernel)

/-- Row (2,11), `t = 102692 + 177147z`: buyer `121140506386 + 208971104256z`. -/
def route11r102692 : Chain :=
  ⟨⟨121140506386, 208971104256⟩, 17,
    [⟨⟨53840225044, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨787785643, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨28360283275, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨9453427723, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨89632499860, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r102692_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121140506386 208971104256 :=
  path (face J) hinv route11r102692 (by decide +kernel)

/-- Row (2,11), `t = 102741 + 177147z`: buyer `121198309138 + 208971104256z`. -/
def route11r102741 : Chain :=
  ⟨⟨121198309138, 208971104256⟩, 17,
    [⟨⟨44837634196, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨67256451316, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r102741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121198309138 208971104256 :=
  path (face J) hinv route11r102741 (by decide +kernel)

/-- Row (2,11), `t = 102825 + 177147z`: buyer `121297399570 + 208971104256z`. -/
def route11r102825 : Chain :=
  ⟨⟨121297399570, 208971104256⟩, 17,
    [⟨⟨35939970226, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨5685815602, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨2804643307, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨56794027051, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨44874292978, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r102825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121297399570 208971104256 :=
  path (face J) hinv route11r102825 (by decide +kernel)

/-- Row (2,11), `t = 102965 + 177147z`: buyer `121462550290 + 208971104256z`. -/
def route11r102965 : Chain :=
  ⟨⟨121462550290, 208971104256⟩, 17,
    [⟨⟨67403086354, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨9607877524, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨33701543227, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨89870781844, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r102965_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121462550290 208971104256 :=
  path (face J) hinv route11r102965 (by decide +kernel)

/-- Row (2,11), `t = 103092 + 177147z`: buyer `121612365586 + 208971104256z`. -/
def route11r103092 : Chain :=
  ⟨⟨121612365586, 208971104256⟩, 17,
    [⟨⟨57718368820, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨44990815483, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨48044391346, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨32029594228, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r103092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121612365586 208971104256 :=
  path (face J) hinv route11r103092 (by decide +kernel)

/-- Row (2,11), `t = 103102 + 177147z`: buyer `121624162066 + 208971104256z`. -/
def route11r103102 : Chain :=
  ⟨⟨121624162066, 208971104256⟩, 17,
    [⟨⟨102620386738, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨22497589810, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨67492769428, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨101239154155, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r103102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121624162066 208971104256 :=
  path (face J) hinv route11r103102 (by decide +kernel)

/-- Row (2,11), `t = 103155 + 177147z`: buyer `121686683410 + 208971104256z`. -/
def route11r103155 : Chain :=
  ⟨⟨121686683410, 208971104256⟩, 17,
    [⟨⟨45018309547, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨101291196619, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨67527464338, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨96147502939, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r103155_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121686683410 208971104256 :=
  path (face J) hinv route11r103155 (by decide +kernel)

/-- Row (2,11), `t = 103222 + 177147z`: buyer `121765719826 + 208971104256z`. -/
def route11r103222 : Chain :=
  ⟨⟨121765719826, 208971104256⟩, 17,
    [⟨⟨22523774635, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4008747979, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨101356985908, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r103222_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121765719826 208971104256 :=
  path (face J) hinv route11r103222 (by decide +kernel)

/-- Row (2,11), `t = 103282 + 177147z`: buyer `121836498706 + 208971104256z`. -/
def route11r103282 : Chain :=
  ⟨⟨121836498706, 208971104256⟩, 17,
    [⟨⟨64177250347, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨352138546, 603979776⟩, true, 26, 26⟩,
     ⟨⟨90147468628, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨11268433531, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r103282_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121836498706 208971104256 :=
  path (face J) hinv route11r103282 (by decide +kernel)

/-- Row (2,11), `t = 103359 + 177147z`: buyer `121927331602 + 208971104256z`. -/
def route11r103359 : Chain :=
  ⟨⟨121927331602, 208971104256⟩, 17,
    [⟨⟨45107337979, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨24084411220, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1585804843, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨42816730987, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r103359_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121927331602 208971104256 :=
  path (face J) hinv route11r103359 (by decide +kernel)

/-- Row (2,11), `t = 103411 + 177147z`: buyer `121988673298 + 208971104256z`. -/
def route11r103411 : Chain :=
  ⟨⟨121988673298, 208971104256⟩, 17,
    [⟨⟨76156928146, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨5718219058, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨9519616018, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨57117696139, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨45130031515, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r103411_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 121988673298 208971104256 :=
  path (face J) hinv route11r103411 (by decide +kernel)

/-- Row (2,11), `t = 103560 + 177147z`: buyer `122164440850 + 208971104256z`. -/
def route11r103560 : Chain :=
  ⟨⟨122164440850, 208971104256⟩, 17,
    [⟨⟨45195057172, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨67792585780, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r103560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122164440850 208971104256 :=
  path (face J) hinv route11r103560 (by decide +kernel)

/-- Row (2,11), `t = 103885 + 177147z`: buyer `122547826450 + 208971104256z`. -/
def route11r103885 : Chain :=
  ⟨⟨122547826450, 208971104256⟩, 17,
    [⟨⟨14344875883, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨45336891700, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r103885_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122547826450 208971104256 :=
  path (face J) hinv route11r103885 (by decide +kernel)

/-- Row (2,11), `t = 104034 + 177147z`: buyer `122723594002 + 208971104256z`. -/
def route11r104034 : Chain :=
  ⟨⟨122723594002, 208971104256⟩, 17,
    [⟨⟨103548032434, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨90803834731, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨4256429716, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨90803834740, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r104034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122723594002 208971104256 :=
  path (face J) hinv route11r104034 (by decide +kernel)

/-- Row (2,11), `t = 104127 + 177147z`: buyer `122833301266 + 208971104256z`. -/
def route11r104127 : Chain :=
  ⟨⟨122833301266, 208971104256⟩, 17,
    [⟨⟨22721251924, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3032921035, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨14378292235, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨97053472603, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r104127_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122833301266 208971104256 :=
  path (face J) hinv route11r104127 (by decide +kernel)

/-- Row (2,11), `t = 104253 + 177147z`: buyer `122981936914 + 208971104256z`. -/
def route11r104253 : Chain :=
  ⟨⟨122981936914, 208971104256⟩, 17,
    [⟨⟨103766009266, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨25941502315, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨115165526644, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨899730676, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨45497492011, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r104253_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 122981936914 208971104256 :=
  path (face J) hinv route11r104253 (by decide +kernel)

/-- Row (2,11), `t = 104317 + 177147z`: buyer `123057434386 + 208971104256z`. -/
def route11r104317 : Chain :=
  ⟨⟨123057434386, 208971104256⟩, 17,
    [⟨⟨16205094235, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨22762711243, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨200062891, 339738624⟩, true, 22, 22⟩,
     ⟨⟨102432200626, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r104317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123057434386 208971104256 :=
  path (face J) hinv route11r104317 (by decide +kernel)

/-- Row (2,11), `t = 104343 + 177147z`: buyer `123088105234 + 208971104256z`. -/
def route11r104343 : Chain :=
  ⟨⟨123088105234, 208971104256⟩, 17,
    [⟨⟨76843298098, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨19210824523, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨11384191828, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨91073538523, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r104343_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123088105234 208971104256 :=
  path (face J) hinv route11r104343 (by decide +kernel)

/-- Row (2,11), `t = 104448 + 177147z`: buyer `123211968274 + 208971104256z`. -/
def route11r104448 : Chain :=
  ⟨⟨123211968274, 208971104256⟩, 17,
    [⟨⟨115380937819, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨24338166571, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨7211308564, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨1068342004, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨11395648180, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r104448_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123211968274 208971104256 :=
  path (face J) hinv route11r104448 (by decide +kernel)

/-- Row (2,11), `t = 104506 + 177147z`: buyer `123280387858 + 208971104256z`. -/
def route11r104506 : Chain :=
  ⟨⟨123280387858, 208971104256⟩, 17,
    [⟨⟨104017827250, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨45607904722, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r104506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123280387858 208971104256 :=
  path (face J) hinv route11r104506 (by decide +kernel)

/-- Row (2,11), `t = 104580 + 177147z`: buyer `123367681810 + 208971104256z`. -/
def route11r104580 : Chain :=
  ⟨⟨123367681810, 208971104256⟩, 17,
    [⟨⟨21661266484, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨91280398708, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r104580_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123367681810 208971104256 :=
  path (face J) hinv route11r104580 (by decide +kernel)

/-- Row (2,11), `t = 104593 + 177147z`: buyer `123383017234 + 208971104256z`. -/
def route11r104593 : Chain :=
  ⟨⟨123383017234, 208971104256⟩, 17,
    [⟨⟨24371954011, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨5783578930, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨19256852539, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨17117202187, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨91291745467, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r104593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123383017234 208971104256 :=
  path (face J) hinv route11r104593 (by decide +kernel)

/-- Row (2,11), `t = 104704 + 177147z`: buyer `123513958162 + 208971104256z`. -/
def route11r104704 : Chain :=
  ⟨⟨123513958162, 208971104256⟩, 17,
    [⟨⟨48795637771, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨25703051995, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨1070960500, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨45694314676, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r104704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123513958162 208971104256 :=
  path (face J) hinv route11r104704 (by decide +kernel)

/-- Row (2,11), `t = 104977 + 177147z`: buyer `123836002066 + 208971104256z`. -/
def route11r104977 : Chain :=
  ⟨⟨123836002066, 208971104256⟩, 17,
    [⟨⟨86973982219, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨77310206452, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨51540137659, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6442517332, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨45813455668, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r104977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123836002066 208971104256 :=
  path (face J) hinv route11r104977 (by decide +kernel)

/-- Row (2,11), `t = 105037 + 177147z`: buyer `123906780946 + 208971104256z`. -/
def route11r105037 : Chain :=
  ⟨⟨123906780946, 208971104256⟩, 17,
    [⟨⟨104546346418, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨25784797780, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨51569595604, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨34379730379, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨91679281003, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r105037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123906780946 208971104256 :=
  path (face J) hinv route11r105037 (by decide +kernel)

/-- Row (2,11), `t = 105103 + 177147z`: buyer `123984637714 + 208971104256z`. -/
def route11r105103 : Chain :=
  ⟨⟨123984637714, 208971104256⟩, 17,
    [⟨⟨73472377906, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨8600333140, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨91736887636, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r105103_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 123984637714 208971104256 :=
  path (face J) hinv route11r105103 (by decide +kernel)

/-- Row (2,11), `t = 105126 + 177147z`: buyer `124011769618 + 208971104256z`. -/
def route11r105126 : Chain :=
  ⟨⟨124011769618, 208971104256⟩, 17,
    [⟨⟨6124038004, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨9677492155, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨91756962676, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r105126_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124011769618 208971104256 :=
  path (face J) hinv route11r105126 (by decide +kernel)

/-- Row (2,11), `t = 105225 + 177147z`: buyer `124128554770 + 208971104256z`. -/
def route11r105225 : Chain :=
  ⟨⟨124128554770, 208971104256⟩, 17,
    [⟨⟨91843372594, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2043268372, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨22960843156, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r105225_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124128554770 208971104256 :=
  path (face J) hinv route11r105225 (by decide +kernel)

/-- Row (2,11), `t = 105250 + 177147z`: buyer `124158045970 + 208971104256z`. -/
def route11r105250 : Chain :=
  ⟨⟨124158045970, 208971104256⟩, 17,
    [⟨⟨5741574580, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨3229635700, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨14533360651, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨45932596660, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r105250_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124158045970 208971104256 :=
  path (face J) hinv route11r105250 (by decide +kernel)

/-- Row (2,11), `t = 105322 + 177147z`: buyer `124242980626 + 208971104256z`. -/
def route11r105322 : Chain :=
  ⟨⟨124242980626, 208971104256⟩, 17,
    [⟨⟨24541823323, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨14543302708, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨103419041428, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨45964018459, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r105322_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124242980626 208971104256 :=
  path (face J) hinv route11r105322 (by decide +kernel)

/-- Row (2,11), `t = 105369 + 177147z`: buyer `124298424082 + 208971104256z`. -/
def route11r105369 : Chain :=
  ⟨⟨124298424082, 208971104256⟩, 17,
    [⟨⟨116398341298, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨29099585332, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨91969059826, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r105369_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124298424082 208971104256 :=
  path (face J) hinv route11r105369 (by decide +kernel)

/-- Row (2,11), `t = 105598 + 177147z`: buyer `124568563474 + 208971104256z`. -/
def route11r105598 : Chain :=
  ⟨⟨124568563474, 208971104256⟩, 17,
    [⟨⟨38883770443, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨384470875, 644972544⟩, false, 15, 15⟩,
     ⟨⟨46084468690, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r105598_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124568563474 208971104256 :=
  path (face J) hinv route11r105598 (by decide +kernel)

/-- Row (2,11), `t = 105649 + 177147z`: buyer `124628725522 + 208971104256z`. -/
def route11r105649 : Chain :=
  ⟨⟨124628725522, 208971104256⟩, 17,
    [⟨⟨58353824818, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨4322505547, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨92213451604, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r105649_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124628725522 208971104256 :=
  path (face J) hinv route11r105649 (by decide +kernel)

/-- Row (2,11), `t = 105685 + 177147z`: buyer `124671192850 + 208971104256z`. -/
def route11r105685 : Chain :=
  ⟨⟨124671192850, 208971104256⟩, 17,
    [⟨⟨105191318962, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨32835211282, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨12971935252, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨92244873403, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r105685_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124671192850 208971104256 :=
  path (face J) hinv route11r105685 (by decide +kernel)

/-- Row (2,11), `t = 105796 + 177147z`: buyer `124802133778 + 208971104256z`. -/
def route11r105796 : Chain :=
  ⟨⟨124802133778, 208971104256⟩, 17,
    [⟨⟨24652273330, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨1155575314, 1934917632⟩, true, 15, 15⟩,
     ⟨⟨46170878644, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r105796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124802133778 208971104256 :=
  path (face J) hinv route11r105796 (by decide +kernel)

/-- Row (2,11), `t = 105958 + 177147z`: buyer `124993236754 + 208971104256z`. -/
def route11r105958 : Chain :=
  ⟨⟨124993236754, 208971104256⟩, 17,
    [⟨⟨24690022075, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨92483155387, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r105958_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 124993236754 208971104256 :=
  path (face J) hinv route11r105958 (by decide +kernel)

/-- Row (2,11), `t = 106020 + 177147z`: buyer `125066374930 + 208971104256z`. -/
def route11r106020 : Chain :=
  ⟨⟨125066374930, 208971104256⟩, 17,
    [⟨⟨46268635339, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨52052214772, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨78078322162, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r106020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125066374930 208971104256 :=
  path (face J) hinv route11r106020 (by decide +kernel)

/-- Row (2,11), `t = 106044 + 177147z`: buyer `125094686482 + 208971104256z`. -/
def route11r106044 : Chain :=
  ⟨⟨125094686482, 208971104256⟩, 17,
    [⟨⟨23139554635, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1626999922, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨11298610, 18874368⟩, true, 21, 21⟩,
     ⟨⟨23139554644, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r106044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125094686482 208971104256 :=
  path (face J) hinv route11r106044 (by decide +kernel)

/-- Row (2,11), `t = 106195 + 177147z`: buyer `125272813330 + 208971104256z`. -/
def route11r106195 : Chain :=
  ⟨⟨125272813330, 208971104256⟩, 17,
    [⟨⟨117310800907, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨46345007764, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨4344844564, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨92690015572, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r106195_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125272813330 208971104256 :=
  path (face J) hinv route11r106195 (by decide +kernel)

/-- Row (2,11), `t = 106333 + 177147z`: buyer `125435604754 + 208971104256z`. -/
def route11r106333 : Chain :=
  ⟨⟨125435604754, 208971104256⟩, 17,
    [⟨⟨66073075732, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨92810465803, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r106333_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125435604754 208971104256 :=
  path (face J) hinv route11r106333 (by decide +kernel)

/-- Row (2,11), `t = 106368 + 177147z`: buyer `125476892434 + 208971104256z`. -/
def route11r106368 : Chain :=
  ⟨⟨125476892434, 208971104256⟩, 17,
    [⟨⟨11605126843, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9791825716, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨46420507387, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r106368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125476892434 208971104256 :=
  path (face J) hinv route11r106368 (by decide +kernel)

/-- Row (2,11), `t = 106414 + 177147z`: buyer `125531156242 + 208971104256z`. -/
def route11r106414 : Chain :=
  ⟨⟨125531156242, 208971104256⟩, 17,
    [⟨⟨46440582427, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r106414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125531156242 208971104256 :=
  path (face J) hinv route11r106414 (by decide +kernel)

/-- Row (2,11), `t = 106468 + 177147z`: buyer `125594857234 + 208971104256z`. -/
def route11r106468 : Chain :=
  ⟨⟨125594857234, 208971104256⟩, 17,
    [⟨⟨105970660786, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨92928297547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17424055828, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨92928297556, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r106468_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125594857234 208971104256 :=
  path (face J) hinv route11r106468 (by decide +kernel)

/-- Row (2,11), `t = 106504 + 177147z`: buyer `125637324562 + 208971104256z`. -/
def route11r106504 : Chain :=
  ⟨⟨125637324562, 208971104256⟩, 17,
    [⟨⟨99268997140, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨46479859723, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨129256507, 214990848⟩, true, 15, 15⟩,
     ⟨⟨92959719355, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r106504_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125637324562 208971104256 :=
  path (face J) hinv route11r106504 (by decide +kernel)

/-- Row (2,11), `t = 106675 + 177147z`: buyer `125839044370 + 208971104256z`. -/
def route11r106675 : Chain :=
  ⟨⟨125839044370, 208971104256⟩, 17,
    [⟨⟨93108972907, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨19640173780, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨258928075, 429981696⟩, true, 16, 16⟩,
     ⟨⟨93108972916, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨88380782875, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r106675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125839044370 208971104256 :=
  path (face J) hinv route11r106675 (by decide +kernel)

/-- Row (2,11), `t = 106687 + 177147z`: buyer `125853200146 + 208971104256z`. -/
def route11r106687 : Chain :=
  ⟨⟨125853200146, 208971104256⟩, 17,
    [⟨⟨24859891387, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨46559723419, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r106687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125853200146 208971104256 :=
  path (face J) hinv route11r106687 (by decide +kernel)

/-- Row (2,11), `t = 106777 + 177147z`: buyer `125959368466 + 208971104256z`. -/
def route11r106777 : Chain :=
  ⟨⟨125959368466, 208971104256⟩, 17,
    [⟨⟨93198001339, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r106777_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 125959368466 208971104256 :=
  path (face J) hinv route11r106777 (by decide +kernel)

/-- Row (2,11), `t = 106828 + 177147z`: buyer `126019530514 + 208971104256z`. -/
def route11r106828 : Chain :=
  ⟨⟨126019530514, 208971104256⟩, 17,
    [⟨⟨69931886635, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨104897830123, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨44253772084, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7375628683, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨46621257778, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r106828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126019530514 208971104256 :=
  path (face J) hinv route11r106828 (by decide +kernel)

/-- Row (2,11), `t = 107152 + 177147z`: buyer `126401736466 + 208971104256z`. -/
def route11r107152 : Chain :=
  ⟨⟨126401736466, 208971104256⟩, 17,
    [⟨⟨99872976916, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨346781170, 573308928⟩, true, 18, 18⟩,
     ⟨⟨93525311755, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r107152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126401736466 208971104256 :=
  path (face J) hinv route11r107152 (by decide +kernel)

/-- Row (2,11), `t = 107233 + 177147z`: buyer `126497287954 + 208971104256z`. -/
def route11r107233 : Chain :=
  ⟨⟨126497287954, 208971104256⟩, 17,
    [⟨⟨99948474388, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨26323878034, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨46798005403, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r107233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126497287954 208971104256 :=
  path (face J) hinv route11r107233 (by decide +kernel)

/-- Row (2,11), `t = 107300 + 177147z`: buyer `126576324370 + 208971104256z`. -/
def route11r107300 : Chain :=
  ⟨⟨126576324370, 208971104256⟩, 17,
    [⟨⟨112512288331, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨93654490267, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r107300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126576324370 208971104256 :=
  path (face J) hinv route11r107300 (by decide +kernel)

/-- Row (2,11), `t = 107323 + 177147z`: buyer `126603456274 + 208971104256z`. -/
def route11r107323 : Chain :=
  ⟨⟨126603456274, 208971104256⟩, 17,
    [⟨⟨52691942962, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨5934537010, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨5557353355, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨93674565307, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r107323_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126603456274 208971104256 :=
  path (face J) hinv route11r107323 (by decide +kernel)

/-- Row (2,11), `t = 107431 + 177147z`: buyer `126730858258 + 208971104256z`. -/
def route11r107431 : Chain :=
  ⟨⟨126730858258, 208971104256⟩, 17,
    [⟨⟨46884415339, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12516627979, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨70326623026, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨118676176363, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r107431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126730858258 208971104256 :=
  path (face J) hinv route11r107431 (by decide +kernel)

/-- Row (2,11), `t = 107463 + 177147z`: buyer `126768606994 + 208971104256z`. -/
def route11r107463 : Chain :=
  ⟨⟨126768606994, 208971104256⟩, 17,
    [⟨⟨106961012146, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨46898380594, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨19785254356, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨79141017259, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r107463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126768606994 208971104256 :=
  path (face J) hinv route11r107463 (by decide +kernel)

/-- Row (2,11), `t = 107486 + 177147z`: buyer `126795738898 + 208971104256z`. -/
def route11r107486 : Chain :=
  ⟨⟨126795738898, 208971104256⟩, 17,
    [⟨⟨79157955547, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨23454209044, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4397664178, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨28176830866, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r107486_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126795738898 208971104256 :=
  path (face J) hinv route11r107486 (by decide +kernel)

/-- Row (2,11), `t = 107506 + 177147z`: buyer `126819331858 + 208971104256z`. -/
def route11r107506 : Chain :=
  ⟨⟨126819331858, 208971104256⟩, 17,
    [⟨⟨46917146395, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r107506_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126819331858 208971104256 :=
  path (face J) hinv route11r107506 (by decide +kernel)

/-- Row (2,11), `t = 107537 + 177147z`: buyer `126855900946 + 208971104256z`. -/
def route11r107537 : Chain :=
  ⟨⟨126855900946, 208971104256⟩, 17,
    [⟨⟨10571325076, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨2474859826, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨93861350452, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r107537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126855900946 208971104256 :=
  path (face J) hinv route11r107537 (by decide +kernel)

/-- Row (2,11), `t = 107650 + 177147z`: buyer `126989201170 + 208971104256z`. -/
def route11r107650 : Chain :=
  ⟨⟨126989201170, 208971104256⟩, 17,
    [⟨⟨70469984971, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨1858095307, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨11744997499, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨118918099675, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r107650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 126989201170 208971104256 :=
  path (face J) hinv route11r107650 (by decide +kernel)

/-- Row (2,11), `t = 107971 + 177147z`: buyer `127367868178 + 208971104256z`. -/
def route11r107971 : Chain :=
  ⟨⟨127367868178, 208971104256⟩, 17,
    [⟨⟨107466638770, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨16772723380, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨94240157707, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r107971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127367868178 208971104256 :=
  path (face J) hinv route11r107971 (by decide +kernel)

/-- Row (2,11), `t = 108060 + 177147z`: buyer `127472856850 + 208971104256z`. -/
def route11r108060 : Chain :=
  ⟨⟨127472856850, 208971104256⟩, 17,
    [⟨⟨60499812916, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨33573098098, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨124485211, 204073344⟩, false, 7, 7⟩,
     ⟨⟨23579459659, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨94317839380, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r108060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127472856850 208971104256 :=
  path (face J) hinv route11r108060 (by decide +kernel)

/-- Row (2,11), `t = 108083 + 177147z`: buyer `127499988754 + 208971104256z`. -/
def route11r108083 : Chain :=
  ⟨⟨127499988754, 208971104256⟩, 17,
    [⟨⟨56666661652, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨13266269236, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨94337914420, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r108083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127499988754 208971104256 :=
  path (face J) hinv route11r108083 (by decide +kernel)

/-- Row (2,11), `t = 108096 + 177147z`: buyer `127515324178 + 208971104256z`. -/
def route11r108096 : Chain :=
  ⟨⟨127515324178, 208971104256⟩, 17,
    [⟨⟨67168565803, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2099017684, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨106142914324, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨23587315291, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨100752848731, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r108096_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127515324178 208971104256 :=
  path (face J) hinv route11r108096 (by decide +kernel)

/-- Row (2,11), `t = 108098 + 177147z`: buyer `127517683474 + 208971104256z`. -/
def route11r108098 : Chain :=
  ⟨⟨127517683474, 208971104256⟩, 17,
    [⟨⟨10626473620, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨47175503419, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨28337262994, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r108098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127517683474 208971104256 :=
  path (face J) hinv route11r108098 (by decide +kernel)

/-- Row (2,11), `t = 108276 + 177147z`: buyer `127727660818 + 208971104256z`. -/
def route11r108276 : Chain :=
  ⟨⟨127727660818, 208971104256⟩, 17,
    [⟨⟨47253185074, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11813296267, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨19934937460, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r108276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127727660818 208971104256 :=
  path (face J) hinv route11r108276 (by decide +kernel)

/-- Row (2,11), `t = 108300 + 177147z`: buyer `127755972370 + 208971104256z`. -/
def route11r108300 : Chain :=
  ⟨⟨127755972370, 208971104256⟩, 17,
    [⟨⟨67295326987, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨70895488564, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨23631830155, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨25235747668, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨29909034226, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r108300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127755972370 208971104256 :=
  path (face J) hinv route11r108300 (by decide +kernel)

/-- Row (2,11), `t = 108303 + 177147z`: buyer `127759511314 + 208971104256z`. -/
def route11r108303 : Chain :=
  ⟨⟨127759511314, 208971104256⟩, 17,
    [⟨⟨35448726187, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨369257563, 603979776⟩, false, 26, 26⟩,
     ⟨⟨39879817012, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨94529936530, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r108303_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 127759511314 208971104256 :=
  path (face J) hinv route11r108303 (by decide +kernel)

/-- Row (2,11), `t = 108681 + 177147z`: buyer `128205418258 + 208971104256z`. -/
def route11r108681 : Chain :=
  ⟨⟨128205418258, 208971104256⟩, 17,
    [⟨⟨47429932699, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨11255345371, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨33766036084, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r108681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128205418258 208971104256 :=
  path (face J) hinv route11r108681 (by decide +kernel)

/-- Row (2,11), `t = 108849 + 177147z`: buyer `128403599122 + 208971104256z`. -/
def route11r108849 : Chain :=
  ⟨⟨128403599122, 208971104256⟩, 17,
    [⟨⟨30060650539, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨53441156530, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨95006500498, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r108849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128403599122 208971104256 :=
  path (face J) hinv route11r108849 (by decide +kernel)

/-- Row (2,11), `t = 109042 + 177147z`: buyer `128631271186 + 208971104256z`. -/
def route11r109042 : Chain :=
  ⟨⟨128631271186, 208971104256⟩, 17,
    [⟨⟨45170926507, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨71381216404, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨11896869547, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨30113950996, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨35690608594, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r109042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128631271186 208971104256 :=
  path (face J) hinv route11r109042 (by decide +kernel)

/-- Row (2,11), `t = 109047 + 177147z`: buyer `128637169426 + 208971104256z`. -/
def route11r109047 : Chain :=
  ⟨⟨128637169426, 208971104256⟩, 17,
    [⟨⟨20076887890, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨23794830091, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨6352452811, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨2823312331, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨120461327380, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r109047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128637169426 208971104256 :=
  path (face J) hinv route11r109047 (by decide +kernel)

/-- Row (2,11), `t = 109114 + 177147z`: buyer `128716205842 + 208971104256z`. -/
def route11r109114 : Chain :=
  ⟨⟨128716205842, 208971104256⟩, 17,
    [⟨⟨67801129003, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨4464271819, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨53571262411, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨5952362491, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r109114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128716205842 208971104256 :=
  path (face J) hinv route11r109114 (by decide +kernel)

/-- Row (2,11), `t = 109122 + 177147z`: buyer `128725643026 + 208971104256z`. -/
def route11r109122 : Chain :=
  ⟨⟨128725643026, 208971104256⟩, 17,
    [⟨⟨45204066667, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨35716793419, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨95244782482, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r109122_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 128725643026 208971104256 :=
  path (face J) hinv route11r109122 (by decide +kernel)

/-- Row (2,11), `t = 109402 + 177147z`: buyer `129055944466 + 208971104256z`. -/
def route11r109402 : Chain :=
  ⟨⟨129055944466, 208971104256⟩, 17,
    [⟨⟨50985064459, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨6049497394, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨25492532212, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨11936146699, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨95489174260, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r109402_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129055944466 208971104256 :=
  path (face J) hinv route11r109402 (by decide +kernel)

/-- Row (2,11), `t = 109473 + 177147z`: buyer `129139699474 + 208971104256z`. -/
def route11r109473 : Chain :=
  ⟨⟨129139699474, 208971104256⟩, 17,
    [⟨⟨71663358772, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨47775571732, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨45349469227, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨23887786258, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r109473_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129139699474 208971104256 :=
  path (face J) hinv route11r109473 (by decide +kernel)

/-- Row (2,11), `t = 109609 + 177147z`: buyer `129300131602 + 208971104256z`. -/
def route11r109609 : Chain :=
  ⟨⟨129300131602, 208971104256⟩, 17,
    [⟨⟨109096986034, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨90811615051, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨80721435691, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨95669849611, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10090179451, 16307453952⟩, false, 26, 26⟩], 17⟩

theorem row11r109609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129300131602 208971104256 :=
  path (face J) hinv route11r109609 (by decide +kernel)

/-- Row (2,11), `t = 109934 + 177147z`: buyer `129683517202 + 208971104256z`. -/
def route11r109934 : Chain :=
  ⟨⟨129683517202, 208971104256⟩, 17,
    [⟨⟨10806959764, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨47976759307, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30360293074, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨28818559378, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r109934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129683517202 208971104256 :=
  path (face J) hinv route11r109934 (by decide +kernel)

/-- Row (2,11), `t = 109948 + 177147z`: buyer `129700032274 + 208971104256z`. -/
def route11r109948 : Chain :=
  ⟨⟨129700032274, 208971104256⟩, 17,
    [⟨⟨40485545803, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨26990363890, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨95965738228, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r109948_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129700032274 208971104256 :=
  path (face J) hinv route11r109948 (by decide +kernel)

/-- Row (2,11), `t = 109984 + 177147z`: buyer `129742499602 + 208971104256z`. -/
def route11r109984 : Chain :=
  ⟨⟨129742499602, 208971104256⟩, 17,
    [⟨⟨109470234034, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨38442222100, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨68341728178, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨95997160027, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r109984_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129742499602 208971104256 :=
  path (face J) hinv route11r109984 (by decide +kernel)

/-- Row (2,11), `t = 110167 + 177147z`: buyer `129958375186 + 208971104256z`. -/
def route11r110167 : Chain :=
  ⟨⟨129958375186, 208971104256⟩, 17,
    [⟨⟨91273920571, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨48078443755, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r110167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 129958375186 208971104256 :=
  path (face J) hinv route11r110167 (by decide +kernel)

/-- Row (2,11), `t = 110292 + 177147z`: buyer `130105831186 + 208971104256z`. -/
def route11r110292 : Chain :=
  ⟨⟨130105831186, 208971104256⟩, 17,
    [⟨⟨72199493236, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24066497746, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r110292_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130105831186 208971104256 :=
  path (face J) hinv route11r110292 (by decide +kernel)

/-- Row (2,11), `t = 110366 + 177147z`: buyer `130193125138 + 208971104256z`. -/
def route11r110366 : Chain :=
  ⟨⟨130193125138, 208971104256⟩, 17,
    [⟨⟨10849427092, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨48165290164, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨121918394548, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨40639463668, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨28931805586, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r110366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130193125138 208971104256 :=
  path (face J) hinv route11r110366 (by decide +kernel)

/-- Row (2,11), `t = 110464 + 177147z`: buyer `130308730642 + 208971104256z`. -/
def route11r110464 : Chain :=
  ⟨⟨130308730642, 208971104256⟩, 17,
    [⟨⟨61013324251, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨81351099028, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨24104029339, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r110464_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130308730642 208971104256 :=
  path (face J) hinv route11r110464 (by decide +kernel)

/-- Row (2,11), `t = 110526 + 177147z`: buyer `130381868818 + 208971104256z`. -/
def route11r110526 : Chain :=
  ⟨⟨130381868818, 208971104256⟩, 17,
    [⟨⟨68678515243, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨48235116331, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨1130510539, 1811939328⟩, true, 26, 26⟩,
     ⟨⟨48235116340, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨103017772891, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r110526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130381868818 208971104256 :=
  path (face J) hinv route11r110526 (by decide +kernel)

/-- Row (2,11), `t = 110530 + 177147z`: buyer `130386587410 + 208971104256z`. -/
def route11r110530 : Chain :=
  ⟨⟨130386587410, 208971104256⟩, 17,
    [⟨⟨17170250194, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20349926155, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨96473723995, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r110530_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130386587410 208971104256 :=
  path (face J) hinv route11r110530 (by decide +kernel)

/-- Row (2,11), `t = 110868 + 177147z`: buyer `130785308434 + 208971104256z`. -/
def route11r110868 : Chain :=
  ⟨⟨130785308434, 208971104256⟩, 17,
    [⟨⟨48384369874, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨122472936235, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨54432416107, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨34445513332, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r110868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130785308434 208971104256 :=
  path (face J) hinv route11r110868 (by decide +kernel)

/-- Row (2,11), `t = 110905 + 177147z`: buyer `130828955410 + 208971104256z`. -/
def route11r110905 : Chain :=
  ⟨⟨130828955410, 208971104256⟩, 17,
    [⟨⟨103371026491, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨54450581851, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨122513809330, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨96801034411, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r110905_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130828955410 208971104256 :=
  path (face J) hinv route11r110905 (by decide +kernel)

/-- Row (2,11), `t = 110928 + 177147z`: buyer `130856087314 + 208971104256z`. -/
def route11r110928 : Chain :=
  ⟨⟨130856087314, 208971104256⟩, 17,
    [⟨⟨22976103115, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨96821109451, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r110928_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130856087314 208971104256 :=
  path (face J) hinv route11r110928 (by decide +kernel)

/-- Row (2,11), `t = 110986 + 177147z`: buyer `130924506898 + 208971104256z`. -/
def route11r110986 : Chain :=
  ⟨⟨130924506898, 208971104256⟩, 17,
    [⟨⟨103446523963, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨48435866731, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨40867762555, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r110986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 130924506898 208971104256 :=
  path (face J) hinv route11r110986 (by decide +kernel)

/-- Row (2,11), `t = 111121 + 177147z`: buyer `131083759378 + 208971104256z`. -/
def route11r111121 : Chain :=
  ⟨⟨131083759378, 208971104256⟩, 17,
    [⟨⟨36371086939, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3836013076, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨48494782603, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r111121_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131083759378 208971104256 :=
  path (face J) hinv route11r111121 (by decide +kernel)

/-- Row (2,11), `t = 111283 + 177147z`: buyer `131274862354 + 208971104256z`. -/
def route11r111283 : Chain :=
  ⟨⟨131274862354, 208971104256⟩, 17,
    [⟨⟨61465687723, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨24282740827, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r111283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131274862354 208971104256 :=
  path (face J) hinv route11r111283 (by decide +kernel)

/-- Row (2,11), `t = 111391 + 177147z`: buyer `131402264338 + 208971104256z`. -/
def route11r111391 : Chain :=
  ⟨⟨131402264338, 208971104256⟩, 17,
    [⟨⟨61525340020, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨72918921556, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨48612614356, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r111391_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131402264338 208971104256 :=
  path (face J) hinv route11r111391 (by decide +kernel)

/-- Row (2,11), `t = 111556 + 177147z`: buyer `131596906258 + 208971104256z`. -/
def route11r111556 : Chain :=
  ⟨⟨131596906258, 208971104256⟩, 17,
    [⟨⟨77983351858, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨30808237771, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨97369245298, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r111556_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131596906258 208971104256 :=
  path (face J) hinv route11r111556 (by decide +kernel)

/-- Row (2,11), `t = 111635 + 177147z`: buyer `131690098450 + 208971104256z`. -/
def route11r111635 : Chain :=
  ⟨⟨131690098450, 208971104256⟩, 17,
    [⟨⟨12179774836, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨73078642900, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨3853756882, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨29264466322, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r111635_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131690098450 208971104256 :=
  path (face J) hinv route11r111635 (by decide +kernel)

/-- Row (2,11), `t = 111646 + 177147z`: buyer `131703074578 + 208971104256z`. -/
def route11r111646 : Chain :=
  ⟨⟨131703074578, 208971104256⟩, 17,
    [⟨⟨97447799755, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8671807378, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨39023133202, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨69374459035, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r111646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131703074578 208971104256 :=
  path (face J) hinv route11r111646 (by decide +kernel)

/-- Row (2,11), `t = 111710 + 177147z`: buyer `131778572050 + 208971104256z`. -/
def route11r111710 : Chain :=
  ⟨⟨131778572050, 208971104256⟩, 17,
    [⟨⟨58568254228, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨18281936395, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨9140968306, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨48751830388, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r111710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131778572050 208971104256 :=
  path (face J) hinv route11r111710 (by decide +kernel)

/-- Row (2,11), `t = 111741 + 177147z`: buyer `131815141138 + 208971104256z`. -/
def route11r111741 : Chain :=
  ⟨⟨131815141138, 208971104256⟩, 17,
    [⟨⟨69433489963, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨10286442955, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨3254694859, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨97530718420, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨104150234971, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r111741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131815141138 208971104256 :=
  path (face J) hinv route11r111741 (by decide +kernel)

/-- Row (2,11), `t = 111805 + 177147z`: buyer `131890638610 + 208971104256z`. -/
def route11r111805 : Chain :=
  ⟨⟨131890638610, 208971104256⟩, 17,
    [⟨⟨61754007259, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨54892450891, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨82338675634, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨48793289707, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r111805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131890638610 208971104256 :=
  path (face J) hinv route11r111805 (by decide +kernel)

/-- Row (2,11), `t = 111836 + 177147z`: buyer `131927207698 + 208971104256z`. -/
def route11r111836 : Chain :=
  ⟨⟨131927207698, 208971104256⟩, 17,
    [⟨⟨117268629067, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨24403409236, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨97613637076, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r111836_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 131927207698 208971104256 :=
  path (face J) hinv route11r111836 (by decide +kernel)

/-- Row (2,11), `t = 111921 + 177147z`: buyer `132027477778 + 208971104256z`. -/
def route11r111921 : Chain :=
  ⟨⟨132027477778, 208971104256⟩, 17,
    [⟨⟨15454519570, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨13039750891, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨52159003570, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨29339439508, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨24421956859, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r111921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132027477778 208971104256 :=
  path (face J) hinv route11r111921 (by decide +kernel)

/-- Row (2,11), `t = 111997 + 177147z`: buyer `132117131026 + 208971104256z`. -/
def route11r111997 : Chain :=
  ⟨⟨132117131026, 208971104256⟩, 17,
    [⟨⟨30930027922, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨407768923, 644972544⟩, true, 15, 15⟩,
     ⟨⟨97754162347, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r111997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132117131026 208971104256 :=
  path (face J) hinv route11r111997 (by decide +kernel)

/-- Row (2,11), `t = 112102 + 177147z`: buyer `132240994066 + 208971104256z`. -/
def route11r112102 : Chain :=
  ⟨⟨132240994066, 208971104256⟩, 17,
    [⟨⟨24461452306, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨241867387, 382205952⟩, false, 19, 19⟩,
     ⟨⟨24461452315, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r112102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132240994066 208971104256 :=
  path (face J) hinv route11r112102 (by decide +kernel)

/-- Row (2,11), `t = 112467 + 177147z`: buyer `132671565586 + 208971104256z`. -/
def route11r112467 : Chain :=
  ⟨⟨132671565586, 208971104256⟩, 17,
    [⟨⟨111941633458, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨62119653931, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨36811646731, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨38388763, 60466176⟩, true, 10, 10⟩,
     ⟨⟨24541097842, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨24541097851, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r112467_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132671565586 208971104256 :=
  path (face J) hinv route11r112467 (by decide +kernel)

/-- Row (2,11), `t = 112483 + 177147z`: buyer `132690439954 + 208971104256z`. -/
def route11r112483 : Chain :=
  ⟨⟨132690439954, 208971104256⟩, 17,
    [⟨⟨104841829099, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨39315685906, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨49089178315, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36816883732, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨49089178324, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r112483_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132690439954 208971104256 :=
  path (face J) hinv route11r112483 (by decide +kernel)

/-- Row (2,11), `t = 112515 + 177147z`: buyer `132728188690 + 208971104256z`. -/
def route11r112515 : Chain :=
  ⟨⟨132728188690, 208971104256⟩, 17,
    [⟨⟨62146166059, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨55994704660, 88159684608⟩, false, 11, 11⟩,
     ⟨⟨88485459211, 139314069504⟩, false, 18, 18⟩,
     ⟨⟨6137892946, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r112515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132728188690 208971104256 :=
  path (face J) hinv route11r112515 (by decide +kernel)

/-- Row (2,11), `t = 112543 + 177147z`: buyer `132761218834 + 208971104256z`. -/
def route11r112543 : Chain :=
  ⟨⟨132761218834, 208971104256⟩, 17,
    [⟨⟨112017278386, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨55254783547, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨98230726315, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r112543_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132761218834 208971104256 :=
  path (face J) hinv route11r112543 (by decide +kernel)

/-- Row (2,11), `t = 112558 + 177147z`: buyer `132778913554 + 208971104256z`. -/
def route11r112558 : Chain :=
  ⟨⟨132778913554, 208971104256⟩, 17,
    [⟨⟨112032208306, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨46627437403, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨49121909362, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨55262147860, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨124339832884, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨41446611028, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r112558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132778913554 208971104256 :=
  path (face J) hinv route11r112558 (by decide +kernel)

/-- Row (2,11), `t = 112627 + 177147z`: buyer `132860309266 + 208971104256z`. -/
def route11r112627 : Chain :=
  ⟨⟨132860309266, 208971104256⟩, 17,
    [⟨⟨112100885938, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨6144002740, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨36864016660, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨27648012340, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨110592049330, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r112627_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 132860309266 208971104256 :=
  path (face J) hinv route11r112627 (by decide +kernel)

/-- Row (2,11), `t = 112759 + 177147z`: buyer `133016022802 + 208971104256z`. -/
def route11r112759 : Chain :=
  ⟨⟨133016022802, 208971104256⟩, 17,
    [⟨⟨36907221403, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨46710702091, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨83041248178, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨49209628555, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r112759_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133016022802 208971104256 :=
  path (face J) hinv route11r112759 (by decide +kernel)

/-- Row (2,11), `t = 112816 + 177147z`: buyer `133083262738 + 208971104256z`. -/
def route11r112816 : Chain :=
  ⟨⟨133083262738, 208971104256⟩, 17,
    [⟨⟨70101471700, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨55388817163, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨98469008299, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r112816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133083262738 208971104256 :=
  path (face J) hinv route11r112816 (by decide +kernel)

/-- Row (2,11), `t = 112866 + 177147z`: buyer `133142245138 + 208971104256z`. -/
def route11r112866 : Chain :=
  ⟨⟨133142245138, 208971104256⟩, 17,
    [⟨⟨112338769330, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨24628162420, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨110826730900, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r112866_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133142245138 208971104256 :=
  path (face J) hinv route11r112866 (by decide +kernel)

/-- Row (2,11), `t = 112930 + 177147z`: buyer `133217742610 + 208971104256z`. -/
def route11r112930 : Chain :=
  ⟨⟨133217742610, 208971104256⟩, 17,
    [⟨⟨105258463291, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨73926382996, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨24642127666, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r112930_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133217742610 208971104256 :=
  path (face J) hinv route11r112930 (by decide +kernel)

/-- Row (2,11), `t = 112941 + 177147z`: buyer `133230718738 + 208971104256z`. -/
def route11r112941 : Chain :=
  ⟨⟨133230718738, 208971104256⟩, 17,
    [⟨⟨46786096018, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨1462065499, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨98578111771, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r112941_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133230718738 208971104256 :=
  path (face J) hinv route11r112941 (by decide +kernel)

/-- Row (2,11), `t = 112967 + 177147z`: buyer `133261389586 + 208971104256z`. -/
def route11r112967 : Chain :=
  ⟨⟨133261389586, 208971104256⟩, 17,
    [⟨⟨11105115796, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨24650201323, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨29613642130, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r112967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133261389586 208971104256 :=
  path (face J) hinv route11r112967 (by decide +kernel)

/-- Row (2,11), `t = 113118 + 177147z`: buyer `133439516434 + 208971104256z`. -/
def route11r113118 : Chain :=
  ⟨⟨133439516434, 208971104256⟩, 17,
    [⟨⟨112589591986, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨49366301140, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5857427467, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨55537088779, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨105433691995, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r113118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133439516434 208971104256 :=
  path (face J) hinv route11r113118 (by decide +kernel)

/-- Row (2,11), `t = 113178 + 177147z`: buyer `133510295314 + 208971104256z`. -/
def route11r113178 : Chain :=
  ⟨⟨133510295314, 208971104256⟩, 17,
    [⟨⟨46884273787, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6593101003, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨976755700, 1528823808⟩, true, 21, 21⟩,
     ⟨⟨98784971956, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r113178_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133510295314 208971104256 :=
  path (face J) hinv route11r113178 (by decide +kernel)

/-- Row (2,11), `t = 113193 + 177147z`: buyer `133527990034 + 208971104256z`. -/
def route11r113193 : Chain :=
  ⟨⟨133527990034, 208971104256⟩, 17,
    [⟨⟨39563848882, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨74098548235, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨49399032187, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r113193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133527990034 208971104256 :=
  path (face J) hinv route11r113193 (by decide +kernel)

/-- Row (2,11), `t = 113302 + 177147z`: buyer `133656571666 + 208971104256z`. -/
def route11r113302 : Chain :=
  ⟨⟨133656571666, 208971104256⟩, 17,
    [⟨⟨7822606843, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨12361650292, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨4635618859, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨49446601300, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r113302_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133656571666 208971104256 :=
  path (face J) hinv route11r113302 (by decide +kernel)

/-- Row (2,11), `t = 113320 + 177147z`: buyer `133677805330 + 208971104256z`. -/
def route11r113320 : Chain :=
  ⟨⟨133677805330, 208971104256⟩, 17,
    [⟨⟨24727228363, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3090903508, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨206292907, 322486272⟩, true, 14, 14⟩,
     ⟨⟨125181593650, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r113320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133677805330 208971104256 :=
  path (face J) hinv route11r113320 (by decide +kernel)

/-- Row (2,11), `t = 113428 + 177147z`: buyer `133805207314 + 208971104256z`. -/
def route11r113428 : Chain :=
  ⟨⟨133805207314, 208971104256⟩, 17,
    [⟨⟨9281548018, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨4405109707, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨99003178900, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r113428_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133805207314 208971104256 :=
  path (face J) hinv route11r113428 (by decide +kernel)

/-- Row (2,11), `t = 113487 + 177147z`: buyer `133874806546 + 208971104256z`. -/
def route11r113487 : Chain :=
  ⟨⟨133874806546, 208971104256⟩, 17,
    [⟨⟨125366073931, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨17629604146, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨29749957003, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨20894345659, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨99054675739, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r113487_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 133874806546 208971104256 :=
  path (face J) hinv route11r113487 (by decide +kernel)

/-- Row (2,11), `t = 113596 + 177147z`: buyer `134003388178 + 208971104256z`. -/
def route11r113596 : Chain :=
  ⟨⟨134003388178, 208971104256⟩, 17,
    [⟨⟨35293073419, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨49574907028, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨24787453492, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r113596_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134003388178 208971104256 :=
  path (face J) hinv route11r113596 (by decide +kernel)

/-- Row (2,11), `t = 113724 + 177147z`: buyer `134154383122 + 208971104256z`. -/
def route11r113724 : Chain :=
  ⟨⟨134154383122, 208971104256⟩, 17,
    [⟨⟨113192760754, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨99261535915, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9305768971, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨99261535924, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r113724_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134154383122 208971104256 :=
  path (face J) hinv route11r113724 (by decide +kernel)

/-- Row (2,11), `t = 113848 + 177147z`: buyer `134300659474 + 208971104256z`. -/
def route11r113848 : Chain :=
  ⟨⟨134300659474, 208971104256⟩, 17,
    [⟨⟨11790455698, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨20960810155, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨9315915634, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨49684883284, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r113848_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134300659474 208971104256 :=
  path (face J) hinv route11r113848 (by decide +kernel)

/-- Row (2,11), `t = 113875 + 177147z`: buyer `134332509970 + 208971104256z`. -/
def route11r113875 : Chain :=
  ⟨⟨134332509970, 208971104256⟩, 17,
    [⟨⟨113343055282, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨24848333227, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r113875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134332509970 208971104256 :=
  path (face J) hinv route11r113875 (by decide +kernel)

/-- Row (2,11), `t = 113908 + 177147z`: buyer `134371438354 + 208971104256z`. -/
def route11r113908 : Chain :=
  ⟨⟨134371438354, 208971104256⟩, 17,
    [⟨⟨62915570587, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨99422136235, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r113908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134371438354 208971104256 :=
  path (face J) hinv route11r113908 (by decide +kernel)

/-- Row (2,11), `t = 113997 + 177147z`: buyer `134476427026 + 208971104256z`. -/
def route11r113997 : Chain :=
  ⟨⟨134476427026, 208971104256⟩, 17,
    [⟨⟨113464485298, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨99499817899, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨131324635, 204073344⟩, false, 7, 7⟩,
     ⟨⟨18656215732, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨99499817908, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r113997_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134476427026 208971104256 :=
  path (face J) hinv route11r113997 (by decide +kernel)

/-- Row (2,11), `t = 114022 + 177147z`: buyer `134505918226 + 208971104256z`. -/
def route11r114022 : Chain :=
  ⟨⟨134505918226, 208971104256⟩, 17,
    [⟨⟨113489368498, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨41985691282, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨23616951346, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨5248211410, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨24880409650, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r114022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134505918226 208971104256 :=
  path (face J) hinv route11r114022 (by decide +kernel)

/-- Row (2,11), `t = 114027 + 177147z`: buyer `134511816466 + 208971104256z`. -/
def route11r114027 : Chain :=
  ⟨⟨134511816466, 208971104256⟩, 17,
    [⟨⟨99526002706, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨6305241394, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨37322251003, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨7872662260, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨53140470706, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨35426980468, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r114027_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134511816466 208971104256 :=
  path (face J) hinv route11r114027 (by decide +kernel)

/-- Row (2,11), `t = 114216 + 177147z`: buyer `134734769938 + 208971104256z`. -/
def route11r114216 : Chain :=
  ⟨⟨134734769938, 208971104256⟩, 17,
    [⟨⟨15771422539, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨2217856276, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨49845483595, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r114216_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134734769938 208971104256 :=
  path (face J) hinv route11r114216 (by decide +kernel)

/-- Row (2,11), `t = 114394 + 177147z`: buyer `134944747282 + 208971104256z`. -/
def route11r114394 : Chain :=
  ⟨⟨134944747282, 208971104256⟩, 17,
    [⟨⟨26655752539, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨99846330571, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨6240395476, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨49923165268, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r114394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 134944747282 208971104256 :=
  path (face J) hinv route11r114394 (by decide +kernel)

/-- Row (2,11), `t = 114495 + 177147z`: buyer `135063891730 + 208971104256z`. -/
def route11r114495 : Chain :=
  ⟨⟨135063891730, 208971104256⟩, 17,
    [⟨⟨10539965332, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨24983621524, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨30014198155, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨84319722667, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨106717149019, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r114495_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135063891730 208971104256 :=
  path (face J) hinv route11r114495 (by decide +kernel)

/-- Row (2,11), `t = 114520 + 177147z`: buyer `135093382930 + 208971104256z`. -/
def route11r114520 : Chain :=
  ⟨⟨135093382930, 208971104256⟩, 17,
    [⟨⟨23720100148, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨99956306836, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r114520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135093382930 208971104256 :=
  path (face J) hinv route11r114520 (by decide +kernel)

/-- Row (2,11), `t = 114651 + 177147z`: buyer `135247916818 + 208971104256z`. -/
def route11r114651 : Chain :=
  ⟨⟨135247916818, 208971104256⟩, 17,
    [⟨⟨40073456818, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨56289739060, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨25017661810, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨25017661819, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r114651_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135247916818 208971104256 :=
  path (face J) hinv route11r114651 (by decide +kernel)

/-- Row (2,11), `t = 114783 + 177147z`: buyer `135403630354 + 208971104256z`. -/
def route11r114783 : Chain :=
  ⟨⟨135403630354, 208971104256⟩, 17,
    [⟨⟨114246813106, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨84531819826, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨100185860539, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r114783_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135403630354 208971104256 :=
  path (face J) hinv route11r114783 (by decide +kernel)

/-- Row (2,11), `t = 114793 + 177147z`: buyer `135415426834 + 208971104256z`. -/
def route11r114793 : Chain :=
  ⟨⟨135415426834, 208971104256⟩, 17,
    [⟨⟨47553291163, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6347598130, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨75145941460, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨100194588820, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r114793_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135415426834 208971104256 :=
  path (face J) hinv route11r114793 (by decide +kernel)

/-- Row (2,11), `t = 114900 + 177147z`: buyer `135541649170 + 208971104256z`. -/
def route11r114900 : Chain :=
  ⟨⟨135541649170, 208971104256⟩, 17,
    [⟨⟨71396424235, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨56411989588, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6267998836, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨107094636379, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r114900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135541649170 208971104256 :=
  path (face J) hinv route11r114900 (by decide +kernel)

/-- Row (2,11), `t = 115066 + 177147z`: buyer `135737470738 + 208971104256z`. -/
def route11r115066 : Chain :=
  ⟨⟨135737470738, 208971104256⟩, 17,
    [⟨⟨80437019698, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨52367851, 80621568⟩, true, 12, 12⟩,
     ⟨⟨100432870804, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r115066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135737470738 208971104256 :=
  path (face J) hinv route11r115066 (by decide +kernel)

/-- Row (2,11), `t = 115125 + 177147z`: buyer `135807069970 + 208971104256z`. -/
def route11r115125 : Chain :=
  ⟨⟨135807069970, 208971104256⟩, 17,
    [⟨⟨35768117179, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨6365956402, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨37681637842, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨3353260987, 5159780352⟩, false, 18, 18⟩,
     ⟨⟨100484367643, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r115125_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 135807069970 208971104256 :=
  path (face J) hinv route11r115125 (by decide +kernel)

/-- Row (2,11), `t = 115383 + 177147z`: buyer `136111419154 + 208971104256z`. -/
def route11r115383 : Chain :=
  ⟨⟨136111419154, 208971104256⟩, 17,
    [⟨⟨114844009906, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨113298251851, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨12588694651, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r115383_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136111419154 208971104256 :=
  path (face J) hinv route11r115383 (by decide +kernel)

/-- Row (2,11), `t = 115387 + 177147z`: buyer `136116137746 + 208971104256z`. -/
def route11r115387 : Chain :=
  ⟨⟨136116137746, 208971104256⟩, 17,
    [⟨⟨56651089771, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨47799357076, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨25178262130, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r115387_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136116137746 208971104256 :=
  path (face J) hinv route11r115387 (by decide +kernel)

/-- Row (2,11), `t = 115512 + 177147z`: buyer `136263593746 + 208971104256z`. -/
def route11r115512 : Chain :=
  ⟨⟨136263593746, 208971104256⟩, 17,
    [⟨⟨63801518059, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨50411075995, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r115512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136263593746 208971104256 :=
  path (face J) hinv route11r115512 (by decide +kernel)

/-- Row (2,11), `t = 115602 + 177147z`: buyer `136369762066 + 208971104256z`. -/
def route11r115602 : Chain :=
  ⟨⟨136369762066, 208971104256⟩, 17,
    [⟨⟨115061986738, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨10641871387, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨100900706491, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r115602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136369762066 208971104256 :=
  path (face J) hinv route11r115602 (by decide +kernel)

/-- Row (2,11), `t = 115625 + 177147z`: buyer `136396893970 + 208971104256z`. -/
def route11r115625 : Chain :=
  ⟨⟨136396893970, 208971104256⟩, 17,
    [⟨⟨121241683531, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨100920781531, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r115625_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136396893970 208971104256 :=
  path (face J) hinv route11r115625 (by decide +kernel)

/-- Row (2,11), `t = 115710 + 177147z`: buyer `136497164050 + 208971104256z`. -/
def route11r115710 : Chain :=
  ⟨⟨136497164050, 208971104256⟩, 17,
    [⟨⟨115169482162, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨75746228914, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨50497485940, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨107849611099, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r115710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136497164050 208971104256 :=
  path (face J) hinv route11r115710 (by decide +kernel)

/-- Row (2,11), `t = 115753 + 177147z`: buyer `136547888914 + 208971104256z`. -/
def route11r115753 : Chain :=
  ⟨⟨136547888914, 208971104256⟩, 17,
    [⟨⟨50516251723, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨50516252875, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨127869262228, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r115753_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136547888914 208971104256 :=
  path (face J) hinv route11r115753 (by decide +kernel)

/-- Row (2,11), `t = 115831 + 177147z`: buyer `136639901458 + 208971104256z`. -/
def route11r115831 : Chain :=
  ⟨⟨136639901458, 208971104256⟩, 17,
    [⟨⟨21325904443, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨42651808939, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨50550292027, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r115831_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136639901458 208971104256 :=
  path (face J) hinv route11r115831 (by decide +kernel)

/-- Row (2,11), `t = 115855 + 177147z`: buyer `136668213010 + 208971104256z`. -/
def route11r115855 : Chain :=
  ⟨⟨136668213010, 208971104256⟩, 17,
    [⟨⟨71989840594, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨75841148116, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨1124841259, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨13498095115, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨101121531922, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r115855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136668213010 208971104256 :=
  path (face J) hinv route11r115855 (by decide +kernel)

/-- Row (2,11), `t = 116058 + 177147z`: buyer `136907681554 + 208971104256z`. -/
def route11r116058 : Chain :=
  ⟨⟨136907681554, 208971104256⟩, 17,
    [⟨⟨115515856306, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨48077320267, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨6331169746, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨50649357979, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r116058_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 136907681554 208971104256 :=
  path (face J) hinv route11r116058 (by decide +kernel)

/-- Row (2,11), `t = 116296 + 177147z`: buyer `137188437778 + 208971104256z`. -/
def route11r116296 : Chain :=
  ⟨⟨137188437778, 208971104256⟩, 17,
    [⟨⟨72263868436, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨101506448971, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r116296_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137188437778 208971104256 :=
  path (face J) hinv route11r116296 (by decide +kernel)

/-- Row (2,11), `t = 116408 + 177147z`: buyer `137320558354 + 208971104256z`. -/
def route11r116408 : Chain :=
  ⟨⟨137320558354, 208971104256⟩, 17,
    [⟨⟨4762697140, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨38101577428, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨101604205684, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r116408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137320558354 208971104256 :=
  path (face J) hinv route11r116408 (by decide +kernel)

/-- Row (2,11), `t = 116569 + 177147z`: buyer `137510481682 + 208971104256z`. -/
def route11r116569 : Chain :=
  ⟨⟨137510481682, 208971104256⟩, 17,
    [⟨⟨27162564283, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨72433504756, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨101744730955, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r116569_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137510481682 208971104256 :=
  path (face J) hinv route11r116569 (by decide +kernel)

/-- Row (2,11), `t = 116681 + 177147z`: buyer `137642602258 + 208971104256z`. -/
def route11r116681 : Chain :=
  ⟨⟨137642602258, 208971104256⟩, 17,
    [⟨⟨11470216852, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨16111799803, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨6451996978, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨795644434, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨101842487668, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r116681_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137642602258 208971104256 :=
  path (face J) hinv route11r116681 (by decide +kernel)

/-- Row (2,11), `t = 116749 + 177147z`: buyer `137722818322 + 208971104256z`. -/
def route11r116749 : Chain :=
  ⟨⟨137722818322, 208971104256⟩, 17,
    [⟨⟨9553297492, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨28659892564, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨25475459986, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨72545352859, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r116749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137722818322 208971104256 :=
  path (face J) hinv route11r116749 (by decide +kernel)

/-- Row (2,11), `t = 116763 + 177147z`: buyer `137739333394 + 208971104256z`. -/
def route11r116763 : Chain :=
  ⟨⟨137739333394, 208971104256⟩, 17,
    [⟨⟨85989987739, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨101914059547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨108831078235, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r116763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137739333394 208971104256 :=
  path (face J) hinv route11r116763 (by decide +kernel)

/-- Row (2,11), `t = 116923 + 177147z`: buyer `137928077074 + 208971104256z`. -/
def route11r116923 : Chain :=
  ⟨⟨137928077074, 208971104256⟩, 17,
    [⟨⟨54490104523, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨16145216155, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨51026855995, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r116923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 137928077074 208971104256 :=
  path (face J) hinv route11r116923 (by decide +kernel)

/-- Row (2,11), `t = 117115 + 177147z`: buyer `138154569490 + 208971104256z`. -/
def route11r117115 : Chain :=
  ⟨⟨138154569490, 208971104256⟩, 17,
    [⟨⟨116567918002, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨28749739195, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨76665971188, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨102221294923, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r117115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138154569490 208971104256 :=
  path (face J) hinv route11r117115 (by decide +kernel)

/-- Row (2,11), `t = 117196 + 177147z`: buyer `138250120978 + 208971104256z`. -/
def route11r117196 : Chain :=
  ⟨⟨138250120978, 208971104256⟩, 17,
    [⟨⟨115078493170, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨1598312404, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨1798101460, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨8091456562, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨51145996987, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r117196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138250120978 208971104256 :=
  path (face J) hinv route11r117196 (by decide +kernel)

/-- Row (2,11), `t = 117204 + 177147z`: buyer `138259558162 + 208971104256z`. -/
def route11r117204 : Chain :=
  ⟨⟨138259558162, 208971104256⟩, 17,
    [⟨⟨76724232427, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨6069006667, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨76724233138, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨102298976596, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r117204_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138259558162 208971104256 :=
  path (face J) hinv route11r117204 (by decide +kernel)

/-- Row (2,11), `t = 117330 + 177147z`: buyer `138408193810 + 208971104256z`. -/
def route11r117330 : Chain :=
  ⟨⟨138408193810, 208971104256⟩, 17,
    [⟨⟨72906373675, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨102408952978, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨400034971, 603979776⟩, true, 26, 26⟩,
     ⟨⟨97208498260, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨109359560539, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r117330_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138408193810 208971104256 :=
  path (face J) hinv route11r117330 (by decide +kernel)

/-- Row (2,11), `t = 117351 + 177147z`: buyer `138432966418 + 208971104256z`. -/
def route11r117351 : Chain :=
  ⟨⟨138432966418, 208971104256⟩, 17,
    [⟨⟨129634529131, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨21605754772, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨51213641140, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r117351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138432966418 208971104256 :=
  path (face J) hinv route11r117351 (by decide +kernel)

/-- Row (2,11), `t = 117388 + 177147z`: buyer `138476613394 + 208971104256z`. -/
def route11r117388 : Chain :=
  ⟨⟨138476613394, 208971104256⟩, 17,
    [⟨⟨9605585332, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨102459576907, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r117388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138476613394 208971104256 :=
  path (face J) hinv route11r117388 (by decide +kernel)

/-- Row (2,11), `t = 117424 + 177147z`: buyer `138519080722 + 208971104256z`. -/
def route11r117424 : Chain :=
  ⟨⟨138519080722, 208971104256⟩, 17,
    [⟨⟨116875474354, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨64857585115, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨25622749675, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r117424_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138519080722 208971104256 :=
  path (face J) hinv route11r117424 (by decide +kernel)

/-- Row (2,11), `t = 117470 + 177147z`: buyer `138573344530 + 208971104256z`. -/
def route11r117470 : Chain :=
  ⟨⟨138573344530, 208971104256⟩, 17,
    [⟨⟨25632787186, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨102531148786, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r117470_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138573344530 208971104256 :=
  path (face J) hinv route11r117470 (by decide +kernel)

/-- Row (2,11), `t = 117477 + 177147z`: buyer `138581602066 + 208971104256z`. -/
def route11r117477 : Chain :=
  ⟨⟨138581602066, 208971104256⟩, 17,
    [⟨⟨116928226738, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨102537258571, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨47524555, 71663616⟩, true, 15, 15⟩,
     ⟨⟨102537258580, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r117477_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138581602066 208971104256 :=
  path (face J) hinv route11r117477 (by decide +kernel)

/-- Row (2,11), `t = 117654 + 177147z`: buyer `138790399762 + 208971104256z`. -/
def route11r117654 : Chain :=
  ⟨⟨138790399762, 208971104256⟩, 17,
    [⟨⟨25672937266, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5415385204, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨30842311051, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨43323081643, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨109661550427, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r117654_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138790399762 208971104256 :=
  path (face J) hinv route11r117654 (by decide +kernel)

/-- Row (2,11), `t = 117699 + 177147z`: buyer `138843483922 + 208971104256z`. -/
def route11r117699 : Chain :=
  ⟨⟨138843483922, 208971104256⟩, 17,
    [⟨⟨65009477611, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨6420689083, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨51365513170, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r117699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138843483922 208971104256 :=
  path (face J) hinv route11r117699 (by decide +kernel)

/-- Row (2,11), `t = 117763 + 177147z`: buyer `138918981394 + 208971104256z`. -/
def route11r117763 : Chain :=
  ⟨⟨138918981394, 208971104256⟩, 17,
    [⟨⟨109763145748, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨14454406027, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨57817624114, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨102786887323, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r117763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138918981394 208971104256 :=
  path (face J) hinv route11r117763 (by decide +kernel)

/-- Row (2,11), `t = 117816 + 177147z`: buyer `138981502738 + 208971104256z`. -/
def route11r117816 : Chain :=
  ⟨⟨138981502738, 208971104256⟩, 17,
    [⟨⟨16268525236, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨102833147188, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨109812545371, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r117816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 138981502738 208971104256 :=
  path (face J) hinv route11r117816 (by decide +kernel)

/-- Row (2,11), `t = 117915 + 177147z`: buyer `139098287890 + 208971104256z`. -/
def route11r117915 : Chain :=
  ⟨⟨139098287890, 208971104256⟩, 17,
    [⟨⟨102919557106, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨36634940020, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r117915_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139098287890 208971104256 :=
  path (face J) hinv route11r117915 (by decide +kernel)

/-- Row (2,11), `t = 117934 + 177147z`: buyer `139120701202 + 208971104256z`. -/
def route11r117934 : Chain :=
  ⟨⟨139120701202, 208971104256⟩, 17,
    [⟨⟨21713092210, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨77202105652, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨102936140875, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r117934_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139120701202 208971104256 :=
  path (face J) hinv route11r117934 (by decide +kernel)

/-- Row (2,11), `t = 118023 + 177147z`: buyer `139225689874 + 208971104256z`. -/
def route11r118023 : Chain :=
  ⟨⟨139225689874, 208971104256⟩, 17,
    [⟨⟨66077817652, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨36668494450, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨135962587, 204073344⟩, false, 7, 7⟩,
     ⟨⟨43458956146, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨103013822548, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r118023_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139225689874 208971104256 :=
  path (face J) hinv route11r118023 (by decide +kernel)

/-- Row (2,11), `t = 118243 + 177147z`: buyer `139485212434 + 208971104256z`. -/
def route11r118243 : Chain :=
  ⟨⟨139485212434, 208971104256⟩, 17,
    [⟨⟨14513321899, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨680311963, 1019215872⟩, false, 22, 22⟩,
     ⟨⟨8163743572, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨103205844658, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r118243_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139485212434 208971104256 :=
  path (face J) hinv route11r118243 (by decide +kernel)

/-- Row (2,11), `t = 118381 + 177147z`: buyer `139648003858 + 208971104256z`. -/
def route11r118381 : Chain :=
  ⟨⟨139648003858, 208971104256⟩, 17,
    [⟨⟨55169581771, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨6457893364, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨25831573723, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨43590780658, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r118381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139648003858 208971104256 :=
  path (face J) hinv route11r118381 (by decide +kernel)

/-- Row (2,11), `t = 118401 + 177147z`: buyer `139671596818 + 208971104256z`. -/
def route11r118401 : Chain :=
  ⟨⟨139671596818, 208971104256⟩, 17,
    [⟨⟨103343751451, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨55178902450, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨36785934964, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r118401_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139671596818 208971104256 :=
  path (face J) hinv route11r118401 (by decide +kernel)

/-- Row (2,11), `t = 118492 + 177147z`: buyer `139778944786 + 208971104256z`. -/
def route11r118492 : Chain :=
  ⟨⟨139778944786, 208971104256⟩, 17,
    [⟨⟨110442622996, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨41415983659, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨32723740171, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨9203552020, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨51711589387, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r118492_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139778944786 208971104256 :=
  path (face J) hinv route11r118492 (by decide +kernel)

/-- Row (2,11), `t = 118546 + 177147z`: buyer `139842645778 + 208971104256z`. -/
def route11r118546 : Chain :=
  ⟨⟨139842645778, 208971104256⟩, 17,
    [⟨⟨117992232370, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨103470311467, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨73661969620, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨19400683348, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨103470311476, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r118546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 139842645778 208971104256 :=
  path (face J) hinv route11r118546 (by decide +kernel)

/-- Row (2,11), `t = 118693 + 177147z`: buyer `140016054034 + 208971104256z`. -/
def route11r118693 : Chain :=
  ⟨⟨140016054034, 208971104256⟩, 17,
    [⟨⟨51799308562, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨1152395506, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨14568555538, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r118693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140016054034 208971104256 :=
  path (face J) hinv route11r118693 (by decide +kernel)

/-- Row (2,11), `t = 118819 + 177147z`: buyer `140164689682 + 208971104256z`. -/
def route11r118819 : Chain :=
  ⟨⟨140164689682, 208971104256⟩, 17,
    [⟨⟨83060556850, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨4101755851, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨103708593460, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r118819_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140164689682 208971104256 :=
  path (face J) hinv route11r118819 (by decide +kernel)

/-- Row (2,11), `t = 118844 + 177147z`: buyer `140194180882 + 208971104256z`. -/
def route11r118844 : Chain :=
  ⟨⟨140194180882, 208971104256⟩, 17,
    [⟨⟨43761268459, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨25932603538, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨38898905266, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨31154262418, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r118844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140194180882 208971104256 :=
  path (face J) hinv route11r118844 (by decide +kernel)

/-- Row (2,11), `t = 118878 + 177147z`: buyer `140234288914 + 208971104256z`. -/
def route11r118878 : Chain :=
  ⟨⟨140234288914, 208971104256⟩, 17,
    [⟨⟨103760090299, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r118878_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140234288914 208971104256 :=
  path (face J) hinv route11r118878 (by decide +kernel)

/-- Row (2,11), `t = 119042 + 177147z`: buyer `140427751186 + 208971104256z`. -/
def route11r119042 : Chain :=
  ⟨⟨140427751186, 208971104256⟩, 17,
    [⟨⟨11702312596, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨51951617074, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12987904114, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨770522635, 1146617856⟩, false, 19, 19⟩,
     ⟨⟨31206166930, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r119042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140427751186 208971104256 :=
  path (face J) hinv route11r119042 (by decide +kernel)

/-- Row (2,11), `t = 119092 + 177147z`: buyer `140486733586 + 208971104256z`. -/
def route11r119092 : Chain :=
  ⟨⟨140486733586, 208971104256⟩, 17,
    [⟨⟨27750465883, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨6585315634, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨12993359419, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨3248339860, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨103946875444, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r119092_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140486733586 208971104256 :=
  path (face J) hinv route11r119092 (by decide +kernel)

/-- Row (2,11), `t = 119114 + 177147z`: buyer `140512685842 + 208971104256z`. -/
def route11r119114 : Chain :=
  ⟨⟨140512685842, 208971104256⟩, 17,
    [⟨⟨11709390484, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨6497879851, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨342661627, 509607936⟩, false, 21, 21⟩,
     ⟨⟨51983038162, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14620229524, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨31225041298, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r119114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140512685842 208971104256 :=
  path (face J) hinv route11r119114 (by decide +kernel)

/-- Row (2,11), `t = 119235 + 177147z`: buyer `140655423250 + 208971104256z`. -/
def route11r119235 : Chain :=
  ⟨⟨140655423250, 208971104256⟩, 17,
    [⟨⟨74090099467, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨104071689748, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32928933106, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r119235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140655423250 208971104256 :=
  path (face J) hinv route11r119235 (by decide +kernel)

/-- Row (2,11), `t = 119335 + 177147z`: buyer `140773388050 + 208971104256z`. -/
def route11r119335 : Chain :=
  ⟨⟨140773388050, 208971104256⟩, 17,
    [⟨⟨27807088987, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨131826199627, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨26039743147, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨104158972594, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r119335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140773388050 208971104256 :=
  path (face J) hinv route11r119335 (by decide +kernel)

/-- Row (2,11), `t = 119365 + 177147z`: buyer `140808777490 + 208971104256z`. -/
def route11r119365 : Chain :=
  ⟨⟨140808777490, 208971104256⟩, 17,
    [⟨⟨118807406002, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨104185157419, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1220919796, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨104185157428, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r119365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140808777490 208971104256 :=
  path (face J) hinv route11r119365 (by decide +kernel)

/-- Row (2,11), `t = 119380 + 177147z`: buyer `140826472210 + 208971104256z`. -/
def route11r119380 : Chain :=
  ⟨⟨140826472210, 208971104256⟩, 17,
    [⟨⟨118822335922, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨41726362132, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨2442146482, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨58611515572, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨52099124923, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32968977490, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r119380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 140826472210 208971104256 :=
  path (face J) hinv route11r119380 (by decide +kernel)

/-- Row (2,11), `t = 119587 + 177147z`: buyer `141070659346 + 208971104256z`. -/
def route11r119587 : Chain :=
  ⟨⟨141070659346, 208971104256⟩, 17,
    [⟨⟨119028368818, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨74308824667, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨26094731284, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨39142096948, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r119587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141070659346 208971104256 :=
  path (face J) hinv route11r119587 (by decide +kernel)

/-- Row (2,11), `t = 119607 + 177147z`: buyer `141094252306 + 208971104256z`. -/
def route11r119607 : Chain :=
  ⟨⟨141094252306, 208971104256⟩, 17,
    [⟨⟨52198190875, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r119607_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141094252306 208971104256 :=
  path (face J) hinv route11r119607 (by decide +kernel)

/-- Row (2,11), `t = 119661 + 177147z`: buyer `141157953298 + 208971104256z`. -/
def route11r119661 : Chain :=
  ⟨⟨141157953298, 208971104256⟩, 17,
    [⟨⟨52221757204, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨11015528212, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨104443514452, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r119661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141157953298 208971104256 :=
  path (face J) hinv route11r119661 (by decide +kernel)

/-- Row (2,11), `t = 119674 + 177147z`: buyer `141173288722 + 208971104256z`. -/
def route11r119674 : Chain :=
  ⟨⟨141173288722, 208971104256⟩, 17,
    [⟨⟨66100341835, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨104454861211, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r119674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141173288722 208971104256 :=
  path (face J) hinv route11r119674 (by decide +kernel)

/-- Row (2,11), `t = 119875 + 177147z`: buyer `141410397970 + 208971104256z`. -/
def route11r119875 : Chain :=
  ⟨⟨141410397970, 208971104256⟩, 17,
    [⟨⟨119315023282, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨88281815275, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨104630299579, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨117709087051, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨88281815284, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r119875_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141410397970 208971104256 :=
  path (face J) hinv route11r119875 (by decide +kernel)

/-- Row (2,11), `t = 120102 + 177147z`: buyer `141678178066 + 208971104256z`. -/
def route11r120102 : Chain :=
  ⟨⟨141678178066, 208971104256⟩, 17,
    [⟨⟨26207107867, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨22112247259, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨37314417268, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r120102_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141678178066 208971104256 :=
  path (face J) hinv route11r120102 (by decide +kernel)

/-- Row (2,11), `t = 120154 + 177147z`: buyer `141739519762 + 208971104256z`. -/
def route11r120154 : Chain :=
  ⟨⟨141739519762, 208971104256⟩, 17,
    [⟨⟨67270904884, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨26218454635, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨104873818546, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨58991522932, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r120154_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141739519762 208971104256 :=
  path (face J) hinv route11r120154 (by decide +kernel)

/-- Row (2,11), `t = 120161 + 177147z`: buyer `141747777298 + 208971104256z`. -/
def route11r120161 : Chain :=
  ⟨⟨141747777298, 208971104256⟩, 17,
    [⟨⟨125998024267, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨49776997204, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨11061555220, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨104879928340, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r120161_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 141747777298 208971104256 :=
  path (face J) hinv route11r120161 (by decide +kernel)

/-- Row (2,11), `t = 120570 + 177147z`: buyer `142230253330 + 208971104256z`. -/
def route11r120570 : Chain :=
  ⟨⟨142230253330, 208971104256⟩, 17,
    [⟨⟨78927686155, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨13154614363, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨78927686164, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨112379459419, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r120570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142230253330 208971104256 :=
  path (face J) hinv route11r120570 (by decide +kernel)

/-- Row (2,11), `t = 120595 + 177147z`: buyer `142259744530 + 208971104256z`. -/
def route11r120595 : Chain :=
  ⟨⟨142259744530, 208971104256⟩, 17,
    [⟨⟨42151035403, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨6668425522, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨7025172562, 10319560704⟩, false, 19, 19⟩,
     ⟨⟨21075517684, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨105258735595, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r120595_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142259744530 208971104256 :=
  path (face J) hinv route11r120595 (by decide +kernel)

/-- Row (2,11), `t = 121056 + 177147z`: buyer `142803562258 + 208971104256z`. -/
def route11r121056 : Chain :=
  ⟨⟨142803562258, 208971104256⟩, 17,
    [⟨⟨26415277291, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2644510411, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨31734124939, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨89151560875, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨112832444251, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r121056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142803562258 208971104256 :=
  path (face J) hinv route11r121056 (by decide +kernel)

/-- Row (2,11), `t = 121141 + 177147z`: buyer `142903832338 + 208971104256z`. -/
def route11r121141 : Chain :=
  ⟨⟨142903832338, 208971104256⟩, 17,
    [⟨⟨84683752498, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨105735299563, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r121141_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 142903832338 208971104256 :=
  path (face J) hinv route11r121141 (by decide +kernel)

/-- Row (2,11), `t = 121276 + 177147z`: buyer `143063084818 + 208971104256z`. -/
def route11r121276 : Chain :=
  ⟨⟨143063084818, 208971104256⟩, 17,
    [⟨⟨84778124338, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨1046643499, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨37679166514, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨105853131316, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r121276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143063084818 208971104256 :=
  path (face J) hinv route11r121276 (by decide +kernel)

/-- Row (2,11), `t = 121299 + 177147z`: buyer `143090216722 + 208971104256z`. -/
def route11r121299 : Chain :=
  ⟨⟨143090216722, 208971104256⟩, 17,
    [⟨⟨120732370354, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨133995776779, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨105873206356, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3308537620, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨29776838923, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨119107357147, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r121299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143090216722 208971104256 :=
  path (face J) hinv route11r121299 (by decide +kernel)

/-- Row (2,11), `t = 121354 + 177147z`: buyer `143155097362 + 208971104256z`. -/
def route11r121354 : Chain :=
  ⟨⟨143155097362, 208971104256⟩, 17,
    [⟨⟨50271200155, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨40262371147, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨134056533835, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨52960605940, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r121354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143155097362 208971104256 :=
  path (face J) hinv route11r121354 (by decide +kernel)

/-- Row (2,11), `t = 121380 + 177147z`: buyer `143185768210 + 208971104256z`. -/
def route11r121380 : Chain :=
  ⟨⟨143185768210, 208971104256⟩, 17,
    [⟨⟨89390170162, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨1862295211, 2717908992⟩, true, 25, 25⟩,
     ⟨⟨52971952699, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨113134434139, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r121380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143185768210 208971104256 :=
  path (face J) hinv route11r121380 (by decide +kernel)

/-- Row (2,11), `t = 121480 + 177147z`: buyer `143303733010 + 208971104256z`. -/
def route11r121480 : Chain :=
  ⟨⟨143303733010, 208971104256⟩, 17,
    [⟨⟨134195722507, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨44731907506, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨621276436, 905969664⟩, true, 25, 25⟩,
     ⟨⟨106031188180, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r121480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143303733010 208971104256 :=
  path (face J) hinv route11r121480 (by decide +kernel)

/-- Row (2,11), `t = 121503 + 177147z`: buyer `143330864914 + 208971104256z`. -/
def route11r121503 : Chain :=
  ⟨⟨143330864914, 208971104256⟩, 17,
    [⟨⟨39769223698, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨106051263220, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r121503_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143330864914 208971104256 :=
  path (face J) hinv route11r121503 (by decide +kernel)

/-- Row (2,11), `t = 121539 + 177147z`: buyer `143373332242 + 208971104256z`. -/
def route11r121539 : Chain :=
  ⟨⟨143373332242, 208971104256⟩, 17,
    [⟨⟨16782612274, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨26520671179, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨100695673675, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨106082685019, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r121539_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143373332242 208971104256 :=
  path (face J) hinv route11r121539 (by decide +kernel)

/-- Row (2,11), `t = 121609 + 177147z`: buyer `143455907602 + 208971104256z`. -/
def route11r121609 : Chain :=
  ⟨⟨143455907602, 208971104256⟩, 17,
    [⟨⟨106143782923, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9445656466, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨42505454098, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨75565251739, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r121609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143455907602 208971104256 :=
  path (face J) hinv route11r121609 (by decide +kernel)

/-- Row (2,11), `t = 121638 + 177147z`: buyer `143490117394 + 208971104256z`. -/
def route11r121638 : Chain :=
  ⟨⟨143490117394, 208971104256⟩, 17,
    [⟨⟨121069786546, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨106169094964, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨59720115979, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨9953352658, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨71745058738, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨67185130411, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r121638_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143490117394 208971104256 :=
  path (face J) hinv route11r121638 (by decide +kernel)

/-- Row (2,11), `t = 121687 + 177147z`: buyer `143547920146 + 208971104256z`. -/
def route11r121687 : Chain :=
  ⟨⟨143547920146, 208971104256⟩, 17,
    [⟨⟨75613719250, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨89616260116, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨106211863531, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r121687_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143547920146 208971104256 :=
  path (face J) hinv route11r121687 (by decide +kernel)

/-- Row (2,11), `t = 121786 + 177147z`: buyer `143664705298 + 208971104256z`. -/
def route11r121786 : Chain :=
  ⟨⟨143664705298, 208971104256⟩, 17,
    [⟨⟨59792778811, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨79723705195, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨106298273458, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨106298273467, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨67266876187, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r121786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143664705298 208971104256 :=
  path (face J) hinv route11r121786 (by decide +kernel)

/-- Row (2,11), `t = 121838 + 177147z`: buyer `143726046994 + 208971104256z`. -/
def route11r121838 : Chain :=
  ⟨⟨143726046994, 208971104256⟩, 17,
    [⟨⟨119636618059, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨119636618203, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨67295597716, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨26585915131, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨50471698258, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r121838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143726046994 208971104256 :=
  path (face J) hinv route11r121838 (by decide +kernel)

/-- Row (2,11), `t = 121852 + 177147z`: buyer `143742562066 + 208971104256z`. -/
def route11r121852 : Chain :=
  ⟨⟨143742562066, 208971104256⟩, 17,
    [⟨⟨39883455028, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨53177940082, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨9464530834, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨42590388754, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨75716246683, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r121852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143742562066 208971104256 :=
  path (face J) hinv route11r121852 (by decide +kernel)

/-- Row (2,11), `t = 121960 + 177147z`: buyer `143869964050 + 208971104256z`. -/
def route11r121960 : Chain :=
  ⟨⟨143869964050, 208971104256⟩, 17,
    [⟨⟨106450145515, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r121960_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143869964050 208971104256 :=
  path (face J) hinv route11r121960 (by decide +kernel)

/-- Row (2,11), `t = 121987 + 177147z`: buyer `143901814546 + 208971104256z`. -/
def route11r121987 : Chain :=
  ⟨⟨143901814546, 208971104256⟩, 17,
    [⟨⟨106473711835, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨19963820971, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨42637574674, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨50533421842, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨79855283899, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r121987_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143901814546 208971104256 :=
  path (face J) hinv route11r121987 (by decide +kernel)

/-- Row (2,11), `t = 122019 + 177147z`: buyer `143939563282 + 208971104256z`. -/
def route11r122019 : Chain :=
  ⟨⟨143939563282, 208971104256⟩, 17,
    [⟨⟨33697785268, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨106501642354, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r122019_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143939563282 208971104256 :=
  path (face J) hinv route11r122019 (by decide +kernel)

/-- Row (2,11), `t = 122049 + 177147z`: buyer `143974952722 + 208971104256z`. -/
def route11r122049 : Chain :=
  ⟨⟨143974952722, 208971104256⟩, 17,
    [⟨⟨42659245234, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨119843805547, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨119843805682, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨29960951419, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨106527827188, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r122049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 143974952722 208971104256 :=
  path (face J) hinv route11r122049 (by decide +kernel)

/-- Row (2,11), `t = 122159 + 177147z`: buyer `144104714002 + 208971104256z`. -/
def route11r122159 : Chain :=
  ⟨⟨144104714002, 208971104256⟩, 17,
    [⟨⟨128093079115, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨6325584148, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨53311919122, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r122159_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144104714002 208971104256 :=
  path (face J) hinv route11r122159 (by decide +kernel)

/-- Row (2,11), `t = 122173 + 177147z`: buyer `144121229074 + 208971104256z`. -/
def route11r122173 : Chain :=
  ⟨⟨144121229074, 208971104256⟩, 17,
    [⟨⟨75915709138, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨140743387, 204073344⟩, false, 7, 7⟩,
     ⟨⟨79977042802, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨53318028916, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r122173_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144121229074 208971104256 :=
  path (face J) hinv route11r122173 (by decide +kernel)

/-- Row (2,11), `t = 122233 + 177147z`: buyer `144192007954 + 208971104256z`. -/
def route11r122233 : Chain :=
  ⟨⟨144192007954, 208971104256⟩, 17,
    [⟨⟨106688427499, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r122233_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144192007954 208971104256 :=
  path (face J) hinv route11r122233 (by decide +kernel)

/-- Row (2,11), `t = 122299 + 177147z`: buyer `144269864722 + 208971104256z`. -/
def route11r122299 : Chain :=
  ⟨⟨144269864722, 208971104256⟩, 17,
    [⟨⟨67550224699, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2814592699, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨106746034132, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨120089288395, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r122299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144269864722 208971104256 :=
  path (face J) hinv route11r122299 (by decide +kernel)

/-- Row (2,11), `t = 122533 + 177147z`: buyer `144545902354 + 208971104256z`. -/
def route11r122533 : Chain :=
  ⟨⟨144545902354, 208971104256⟩, 17,
    [⟨⟨106950275803, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨80212706875, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r122533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144545902354 208971104256 :=
  path (face J) hinv route11r122533 (by decide +kernel)

/-- Row (2,11), `t = 122584 + 177147z`: buyer `144606064402 + 208971104256z`. -/
def route11r122584 : Chain :=
  ⟨⟨144606064402, 208971104256⟩, 17,
    [⟨⟨122011366834, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨53497395019, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨40123046260, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨40123046251, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨60184569403, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r122584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144606064402 208971104256 :=
  path (face J) hinv route11r122584 (by decide +kernel)

/-- Row (2,11), `t = 122838 + 177147z`: buyer `144905694994 + 208971104256z`. -/
def route11r122838 : Chain :=
  ⟨⟨144905694994, 208971104256⟩, 17,
    [⟨⟨26804122066, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨20103091723, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨30154637332, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨114493388635, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r122838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 144905694994 208971104256 :=
  path (face J) hinv route11r122838 (by decide +kernel)

/-- Row (2,11), `t = 122932 + 177147z`: buyer `145016581906 + 208971104256z`. -/
def route11r122932 : Chain :=
  ⟨⟨145016581906, 208971104256⟩, 17,
    [⟨⟨33949926802, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨19096833835, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨53649267058, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r122932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145016581906 208971104256 :=
  path (face J) hinv route11r122932 (by decide +kernel)

/-- Row (2,11), `t = 123000 + 177147z`: buyer `145096797970 + 208971104256z`. -/
def route11r123000 : Chain :=
  ⟨⟨145096797970, 208971104256⟩, 17,
    [⟨⟨67937412466, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13419735796, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨26839471627, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨20129603698, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨114644383579, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r123000_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145096797970 208971104256 :=
  path (face J) hinv route11r123000 (by decide +kernel)

/-- Row (2,11), `t = 123018 + 177147z`: buyer `145118031634 + 208971104256z`. -/
def route11r123018 : Chain :=
  ⟨⟨145118031634, 208971104256⟩, 17,
    [⟨⟨13421699659, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14332645108, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨57330580402, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨38220386932, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r123018_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145118031634 208971104256 :=
  path (face J) hinv route11r123018 (by decide +kernel)

/-- Row (2,11), `t = 123042 + 177147z`: buyer `145146343186 + 208971104256z`. -/
def route11r123042 : Chain :=
  ⟨⟨145146343186, 208971104256⟩, 17,
    [⟨⟨107394545170, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨50970457963, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r123042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145146343186 208971104256 :=
  path (face J) hinv route11r123042 (by decide +kernel)

/-- Row (2,11), `t = 123118 + 177147z`: buyer `145235996434 + 208971104256z`. -/
def route11r123118 : Chain :=
  ⟨⟨145235996434, 208971104256⟩, 17,
    [⟨⟨122542871986, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨107460880075, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨30223372402, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨120893490388, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨107460880084, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r123118_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145235996434 208971104256 :=
  path (face J) hinv route11r123118 (by decide +kernel)

/-- Row (2,11), `t = 123466 + 177147z`: buyer `145646513938 + 208971104256z`. -/
def route11r123466 : Chain :=
  ⟨⟨145646513938, 208971104256⟩, 17,
    [⟨⟨28769681755, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨53882312050, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨121235201812, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨107764623892, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨90926401627, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r123466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145646513938 208971104256 :=
  path (face J) hinv route11r123466 (by decide +kernel)

/-- Row (2,11), `t = 123478 + 177147z`: buyer `145660669714 + 208971104256z`. -/
def route11r123478 : Chain :=
  ⟨⟨145660669714, 208971104256⟩, 17,
    [⟨⟨80831323540, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨8525178676, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨26943774580, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨53887549042, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r123478_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145660669714 208971104256 :=
  path (face J) hinv route11r123478 (by decide +kernel)

/-- Row (2,11), `t = 123723 + 177147z`: buyer `145949683474 + 208971104256z`. -/
def route11r123723 : Chain :=
  ⟨⟨145949683474, 208971104256⟩, 17,
    [⟨⟨107988940891, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r123723_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145949683474 208971104256 :=
  path (face J) hinv route11r123723 (by decide +kernel)

/-- Row (2,11), `t = 123754 + 177147z`: buyer `145986252562 + 208971104256z`. -/
def route11r123754 : Chain :=
  ⟨⟨145986252562, 208971104256⟩, 17,
    [⟨⟨123175900594, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨43255185940, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨10126499860, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨3797437483, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨13501999819, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨34176937042, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r123754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 145986252562 208971104256 :=
  path (face J) hinv route11r123754 (by decide +kernel)

/-- Row (2,11), `t = 123810 + 177147z`: buyer `146052312850 + 208971104256z`. -/
def route11r123810 : Chain :=
  ⟨⟨146052312850, 208971104256⟩, 17,
    [⟨⟨121572986482, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨2704672459, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨108064876843, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17096201227, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨115399358299, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r123810_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146052312850 208971104256 :=
  path (face J) hinv route11r123810 (by decide +kernel)

/-- Row (2,11), `t = 123828 + 177147z`: buyer `146073546514 + 208971104256z`. -/
def route11r123828 : Chain :=
  ⟨⟨146073546514, 208971104256⟩, 17,
    [⟨⟨54040293883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨57708067762, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨68394746971, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r123828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146073546514 208971104256 :=
  path (face J) hinv route11r123828 (by decide +kernel)

/-- Row (2,11), `t = 123838 + 177147z`: buyer `146085342994 + 208971104256z`. -/
def route11r123838 : Chain :=
  ⟨⟨146085342994, 208971104256⟩, 17,
    [⟨⟨123259508146, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨27022329019, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r123838_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146085342994 208971104256 :=
  path (face J) hinv route11r123838 (by decide +kernel)

/-- Row (2,11), `t = 124039 + 177147z`: buyer `146322452242 + 208971104256z`. -/
def route11r124039 : Chain :=
  ⟨⟨146322452242, 208971104256⟩, 17,
    [⟨⟨123459569074, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨108264754459, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨77075201179, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r124039_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146322452242 208971104256 :=
  path (face J) hinv route11r124039 (by decide +kernel)

/-- Row (2,11), `t = 124098 + 177147z`: buyer `146392051474 + 208971104256z`. -/
def route11r124098 : Chain :=
  ⟨⟨146392051474, 208971104256⟩, 17,
    [⟨⟨7615986418, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨108316251307, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r124098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146392051474 208971104256 :=
  path (face J) hinv route11r124098 (by decide +kernel)

/-- Row (2,11), `t = 124156 + 177147z`: buyer `146460471058 + 208971104256z`. -/
def route11r124156 : Chain :=
  ⟨⟨146460471058, 208971104256⟩, 17,
    [⟨⟨123576022450, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨19286975611, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨54183437659, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r124156_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146460471058 208971104256 :=
  path (face J) hinv route11r124156 (by decide +kernel)

/-- Row (2,11), `t = 124246 + 177147z`: buyer `146566639378 + 208971104256z`. -/
def route11r124246 : Chain :=
  ⟨⟨146566639378, 208971104256⟩, 17,
    [⟨⟨86854304818, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨105903739, 150994944⟩, true, 24, 24⟩,
     ⟨⟨27111357460, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨108445429819, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r124246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146566639378 208971104256 :=
  path (face J) hinv route11r124246 (by decide +kernel)

/-- Row (2,11), `t = 124297 + 177147z`: buyer `146626801426 + 208971104256z`. -/
def route11r124297 : Chain :=
  ⟨⟨146626801426, 208971104256⟩, 17,
    [⟨⟨81367457995, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨6436293067, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨54244972018, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r124297_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146626801426 208971104256 :=
  path (face J) hinv route11r124297 (by decide +kernel)

/-- Row (2,11), `t = 124500 + 177147z`: buyer `146866269970 + 208971104256z`. -/
def route11r124500 : Chain :=
  ⟨⟨146866269970, 208971104256⟩, 17,
    [⟨⟨108667128043, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17191479259, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨20375086546, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨51574437739, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r124500_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146866269970 208971104256 :=
  path (face J) hinv route11r124500 (by decide +kernel)

/-- Row (2,11), `t = 124584 + 177147z`: buyer `146965360402 + 208971104256z`. -/
def route11r124584 : Chain :=
  ⟨⟨146965360402, 208971104256⟩, 17,
    [⟨⟨40777667092, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨54370222804, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r124584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 146965360402 208971104256 :=
  path (face J) hinv route11r124584 (by decide +kernel)

/-- Row (2,11), `t = 124644 + 177147z`: buyer `147036139282 + 208971104256z`. -/
def route11r124644 : Chain :=
  ⟨⟨147036139282, 208971104256⟩, 17,
    [⟨⟨124061742514, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨103268180116, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨15298989643, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨15298989490, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨108792815275, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r124644_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147036139282 208971104256 :=
  path (face J) hinv route11r124644 (by decide +kernel)

/-- Row (2,11), `t = 124792 + 177147z`: buyer `147210727186 + 208971104256z`. -/
def route11r124792 : Chain :=
  ⟨⟨147210727186, 208971104256⟩, 17,
    [⟨⟨25847699698, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨108921993787, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r124792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147210727186 208971104256 :=
  path (face J) hinv route11r124792 (by decide +kernel)

/-- Row (2,11), `t = 124900 + 177147z`: buyer `147338129170 + 208971104256z`. -/
def route11r124900 : Chain :=
  ⟨⟨147338129170, 208971104256⟩, 17,
    [⟨⟨68986851499, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨54508129579, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨54508129588, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨103480277275, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r124900_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147338129170 208971104256 :=
  path (face J) hinv route11r124900 (by decide +kernel)

/-- Row (2,11), `t = 124917 + 177147z`: buyer `147358183186 + 208971104256z`. -/
def route11r124917 : Chain :=
  ⟨⟨147358183186, 208971104256⟩, 17,
    [⟨⟨77620771387, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨109031097259, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r124917_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147358183186 208971104256 :=
  path (face J) hinv route11r124917 (by decide +kernel)

/-- Row (2,11), `t = 124942 + 177147z`: buyer `147387674386 + 208971104256z`. -/
def route11r124942 : Chain :=
  ⟨⟨147387674386, 208971104256⟩, 17,
    [⟨⟨58227229387, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨20447421940, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨6815807371, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨27263229490, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨46006699762, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r124942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147387674386 208971104256 :=
  path (face J) hinv route11r124942 (by decide +kernel)

/-- Row (2,11), `t = 125042 + 177147z`: buyer `147505639186 + 208971104256z`. -/
def route11r125042 : Chain :=
  ⟨⟨147505639186, 208971104256⟩, 17,
    [⟨⟨70007559220, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨43705374571, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨92087044363, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨109140200731, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r125042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147505639186 208971104256 :=
  path (face J) hinv route11r125042 (by decide +kernel)

/-- Row (2,11), `t = 125130 + 177147z`: buyer `147609448210 + 208971104256z`. -/
def route11r125130 : Chain :=
  ⟨⟨147609448210, 208971104256⟩, 17,
    [⟨⟨40956378580, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨61434567892, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨51835416715, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨54608504788, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r125130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147609448210 208971104256 :=
  path (face J) hinv route11r125130 (by decide +kernel)

/-- Row (2,11), `t = 125151 + 177147z`: buyer `147634220818 + 208971104256z`. -/
def route11r125151 : Chain :=
  ⟨⟨147634220818, 208971104256⟩, 17,
    [⟨⟨124566373810, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨15361219540, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨25922058004, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨27308834740, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r125151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147634220818 208971104256 :=
  path (face J) hinv route11r125151 (by decide +kernel)

/-- Row (2,11), `t = 125187 + 177147z`: buyer `147676688146 + 208971104256z`. -/
def route11r125187 : Chain :=
  ⟨⟨147676688146, 208971104256⟩, 17,
    [⟨⟨69145372018, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨7682819122, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨109266760756, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨116682815323, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r125187_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147676688146 208971104256 :=
  path (face J) hinv route11r125187 (by decide +kernel)

/-- Row (2,11), `t = 125248 + 177147z`: buyer `147748646674 + 208971104256z`. -/
def route11r125248 : Chain :=
  ⟨⟨147748646674, 208971104256⟩, 17,
    [⟨⟨29184917851, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨40995001234, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨720615250, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨54660001627, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r125248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147748646674 208971104256 :=
  path (face J) hinv route11r125248 (by decide +kernel)

/-- Row (2,11), `t = 125403 + 177147z`: buyer `147931492114 + 208971104256z`. -/
def route11r125403 : Chain :=
  ⟨⟨147931492114, 208971104256⟩, 17,
    [⟨⟨4329042292, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨27363822868, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨54727645780, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r125403_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 147931492114 208971104256 :=
  path (face J) hinv route11r125403 (by decide +kernel)

/-- Row (2,11), `t = 125529 + 177147z`: buyer `148080127762 + 208971104256z`. -/
def route11r125529 : Chain :=
  ⟨⟨148080127762, 208971104256⟩, 17,
    [⟨⟨82173950875, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨109565266987, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨109565267860, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r125529_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148080127762 208971104256 :=
  path (face J) hinv route11r125529 (by decide +kernel)

/-- Row (2,11), `t = 125552 + 177147z`: buyer `148107259666 + 208971104256z`. -/
def route11r125552 : Chain :=
  ⟨⟨148107259666, 208971104256⟩, 17,
    [⟨⟨131650897483, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨61641755380, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨109585342900, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r125552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148107259666 208971104256 :=
  path (face J) hinv route11r125552 (by decide +kernel)

/-- Row (2,11), `t = 125588 + 177147z`: buyer `148149726994 + 208971104256z`. -/
def route11r125588 : Chain :=
  ⟨⟨148149726994, 208971104256⟩, 17,
    [⟨⟨131688646219, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨109616764699, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r125588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148149726994 208971104256 :=
  path (face J) hinv route11r125588 (by decide +kernel)

/-- Row (2,11), `t = 125614 + 177147z`: buyer `148180397842 + 208971104256z`. -/
def route11r125614 : Chain :=
  ⟨⟨148180397842, 208971104256⟩, 17,
    [⟨⟨125027210674, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨19513468027, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨54819728596, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨109639458226, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨27409864555, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r125614_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148180397842 208971104256 :=
  path (face J) hinv route11r125614 (by decide +kernel)

/-- Row (2,11), `t = 125647 + 177147z`: buyer `148219326226 + 208971104256z`. -/
def route11r125647 : Chain :=
  ⟨⟨148219326226, 208971104256⟩, 17,
    [⟨⟨117111566395, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨61688397115, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨61688397259, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨13708532692, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r125647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148219326226 208971104256 :=
  path (face J) hinv route11r125647 (by decide +kernel)

/-- Row (2,11), `t = 125680 + 177147z`: buyer `148258254610 + 208971104256z`. -/
def route11r125680 : Chain :=
  ⟨⟨148258254610, 208971104256⟩, 17,
    [⟨⟨70364757556, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨109697064850, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨54848532340, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨46278449236, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r125680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148258254610 208971104256 :=
  path (face J) hinv route11r125680 (by decide +kernel)

/-- Row (2,11), `t = 125703 + 177147z`: buyer `148285386514 + 208971104256z`. -/
def route11r125703 : Chain :=
  ⟨⟨148285386514, 208971104256⟩, 17,
    [⟨⟨125115794866, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨27429284971, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14645470258, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨34715188756, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨92573836786, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r125703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148285386514 208971104256 :=
  path (face J) hinv route11r125703 (by decide +kernel)

/-- Row (2,11), `t = 125795 + 177147z`: buyer `148393914130 + 208971104256z`. -/
def route11r125795 : Chain :=
  ⟨⟨148393914130, 208971104256⟩, 17,
    [⟨⟨65952850708, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨109797440050, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r125795_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148393914130 208971104256 :=
  path (face J) hinv route11r125795 (by decide +kernel)

/-- Row (2,11), `t = 125796 + 177147z`: buyer `148395093778 + 208971104256z`. -/
def route11r125796 : Chain :=
  ⟨⟨148395093778, 208971104256⟩, 17,
    [⟨⟨109798312852, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨10293591826, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨34740872434, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r125796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148395093778 208971104256 :=
  path (face J) hinv route11r125796 (by decide +kernel)

/-- Row (2,11), `t = 125825 + 177147z`: buyer `148429303570 + 208971104256z`. -/
def route11r125825 : Chain :=
  ⟨⟨148429303570, 208971104256⟩, 17,
    [⟨⟨12369108628, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨15443947243, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨52123321972, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨109823624884, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r125825_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148429303570 208971104256 :=
  path (face J) hinv route11r125825 (by decide +kernel)

/-- Row (2,11), `t = 126012 + 177147z`: buyer `148649897746 + 208971104256z`. -/
def route11r126012 : Chain :=
  ⟨⟨148649897746, 208971104256⟩, 17,
    [⟨⟨54993421819, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3262549195, 4586471424⟩, true, 21, 21⟩,
     ⟨⟨123735198763, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨69601049515, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r126012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148649897746 208971104256 :=
  path (face J) hinv route11r126012 (by decide +kernel)

/-- Row (2,11), `t = 126015 + 177147z`: buyer `148653436690 + 208971104256z`. -/
def route11r126015 : Chain :=
  ⟨⟨148653436690, 208971104256⟩, 17,
    [⟨⟨54994731067, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14681820907, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨69602706523, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r126015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148653436690 208971104256 :=
  path (face J) hinv route11r126015 (by decide +kernel)

/-- Row (2,11), `t = 126052 + 177147z`: buyer `148697083666 + 208971104256z`. -/
def route11r126052 : Chain :=
  ⟨⟨148697083666, 208971104256⟩, 17,
    [⟨⟨125463164338, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨110021756779, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨46415428372, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨41258158804, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨41258158795, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r126052_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148697083666 208971104256 :=
  path (face J) hinv route11r126052 (by decide +kernel)

/-- Row (2,11), `t = 126075 + 177147z`: buyer `148724215570 + 208971104256z`. -/
def route11r126075 : Chain :=
  ⟨⟨148724215570, 208971104256⟩, 17,
    [⟨⟨82531373842, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨61898530420, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨10316421739, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨110041831828, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r126075_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148724215570 208971104256 :=
  path (face J) hinv route11r126075 (by decide +kernel)

/-- Row (2,11), `t = 126177 + 177147z`: buyer `148844539666 + 208971104256z`. -/
def route11r126177 : Chain :=
  ⟨⟨148844539666, 208971104256⟩, 17,
    [⟨⟨125587580338, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨110130860251, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨41299072660, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨13067284699, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨39201854068, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r126177_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 148844539666 208971104256 :=
  path (face J) hinv route11r126177 (by decide +kernel)

/-- Row (2,11), `t = 126317 + 177147z`: buyer `149009690386 + 208971104256z`. -/
def route11r126317 : Chain :=
  ⟨⟨149009690386, 208971104256⟩, 17,
    [⟨⟨66226529044, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨41344896052, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨55126528075, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r126317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149009690386 208971104256 :=
  path (face J) hinv route11r126317 (by decide +kernel)

/-- Row (2,11), `t = 126394 + 177147z`: buyer `149100523282 + 208971104256z`. -/
def route11r126394 : Chain :=
  ⟨⟨149100523282, 208971104256⟩, 17,
    [⟨⟨55160131924, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7756893460, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨124110296875, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r126394_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149100523282 208971104256 :=
  path (face J) hinv route11r126394 (by decide +kernel)

/-- Row (2,11), `t = 126436 + 177147z`: buyer `149150068498 + 208971104256z`. -/
def route11r126436 : Chain :=
  ⟨⟨149150068498, 208971104256⟩, 17,
    [⟨⟨31037884498, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨27589230667, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨4364701876, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨545587732, 764411904⟩, true, 20, 20⟩,
     ⟨⟨93113653492, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r126436_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149150068498 208971104256 :=
  path (face J) hinv route11r126436 (by decide +kernel)

/-- Row (2,11), `t = 126447 + 177147z`: buyer `149163044626 + 208971104256z`. -/
def route11r126447 : Chain :=
  ⟨⟨149163044626, 208971104256⟩, 17,
    [⟨⟨78571480267, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨33147343243, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨110366523739, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨82774892818, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r126447_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149163044626 208971104256 :=
  path (face J) hinv route11r126447 (by decide +kernel)

/-- Row (2,11), `t = 126680 + 177147z`: buyer `149437902610 + 208971104256z`. -/
def route11r126680 : Chain :=
  ⟨⟨149437902610, 208971104256⟩, 17,
    [⟨⟨110569892635, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r126680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149437902610 208971104256 :=
  path (face J) hinv route11r126680 (by decide +kernel)

/-- Row (2,11), `t = 126688 + 177147z`: buyer `149447339794 + 208971104256z`. -/
def route11r126688 : Chain :=
  ⟨⟨149447339794, 208971104256⟩, 17,
    [⟨⟨27644218804, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7774936498, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨139948857748, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r126688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149447339794 208971104256 :=
  path (face J) hinv route11r126688 (by decide +kernel)

/-- Row (2,11), `t = 126706 + 177147z`: buyer `149468573458 + 208971104256z`. -/
def route11r126706 : Chain :=
  ⟨⟨149468573458, 208971104256⟩, 17,
    [⟨⟨29524656475, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨124416659467, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨104976555796, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨23328123643, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨27648146539, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r126706_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149468573458 208971104256 :=
  path (face J) hinv route11r126706 (by decide +kernel)

/-- Row (2,11), `t = 126739 + 177147z`: buyer `149507501842 + 208971104256z`. -/
def route11r126739 : Chain :=
  ⟨⟨149507501842, 208971104256⟩, 17,
    [⟨⟨140005196020, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨461442907, 644972544⟩, true, 15, 15⟩,
     ⟨⟨27655347412, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13827673684, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r126739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149507501842 208971104256 :=
  path (face J) hinv route11r126739 (by decide +kernel)

/-- Row (2,11), `t = 126754 + 177147z`: buyer `149525196562 + 208971104256z`. -/
def route11r126754 : Chain :=
  ⟨⟨149525196562, 208971104256⟩, 17,
    [⟨⟨126161884594, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨13829310235, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r126754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149525196562 208971104256 :=
  path (face J) hinv route11r126754 (by decide +kernel)

/-- Row (2,11), `t = 126907 + 177147z`: buyer `149705682706 + 208971104256z`. -/
def route11r126907 : Chain :=
  ⟨⟨149705682706, 208971104256⟩, 17,
    [⟨⟨124614027604, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨41538009547, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨110768024539, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r126907_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149705682706 208971104256 :=
  path (face J) hinv route11r126907 (by decide +kernel)

/-- Row (2,11), `t = 126942 + 177147z`: buyer `149746970386 + 208971104256z`. -/
def route11r126942 : Chain :=
  ⟨⟨149746970386, 208971104256⟩, 17,
    [⟨⟨62324197579, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨26293020850, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨27699643378, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r126942_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 149746970386 208971104256 :=
  path (face J) hinv route11r126942 (by decide +kernel)

/-- Row (2,11), `t = 127410 + 177147z`: buyer `150299045650 + 208971104256z`. -/
def route11r127410 : Chain :=
  ⟨⟨150299045650, 208971104256⟩, 17,
    [⟨⟨41702646331, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨10425661579, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨111207056914, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r127410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150299045650 208971104256 :=
  path (face J) hinv route11r127410 (by decide +kernel)

/-- Row (2,11), `t = 127455 + 177147z`: buyer `150352129810 + 208971104256z`. -/
def route11r127455 : Chain :=
  ⟨⟨150352129810, 208971104256⟩, 17,
    [⟨⟨11733011803, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨55623167083, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨118796744539, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r127455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150352129810 208971104256 :=
  path (face J) hinv route11r127455 (by decide +kernel)

/-- Row (2,11), `t = 127527 + 177147z`: buyer `150437064466 + 208971104256z`. -/
def route11r127527 : Chain :=
  ⟨⟨150437064466, 208971104256⟩, 17,
    [⟨⟨83481883291, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨46958559346, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨55654588882, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r127527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150437064466 208971104256 :=
  path (face J) hinv route11r127527 (by decide +kernel)

/-- Row (2,11), `t = 127558 + 177147z`: buyer `150473633554 + 208971104256z`. -/
def route11r127558 : Chain :=
  ⟨⟨150473633554, 208971104256⟩, 17,
    [⟨⟨126962128306, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨19815457915, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨20875544011, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨13917029428, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r127558_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150473633554 208971104256 :=
  path (face J) hinv route11r127558 (by decide +kernel)

/-- Row (2,11), `t = 127670 + 177147z`: buyer `150605754130 + 208971104256z`. -/
def route11r127670 : Chain :=
  ⟨⟨150605754130, 208971104256⟩, 17,
    [⟨⟨62681620555, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨6964624459, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨94022430868, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨111433992139, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨52887617362, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r127670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150605754130 208971104256 :=
  path (face J) hinv route11r127670 (by decide +kernel)

/-- Row (2,11), `t = 127779 + 177147z`: buyer `150734335762 + 208971104256z`. -/
def route11r127779 : Chain :=
  ⟨⟨150734335762, 208971104256⟩, 17,
    [⟨⟨79399156267, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2791376587, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨33496519051, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨111529130347, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨119098734427, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r127779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150734335762 208971104256 :=
  path (face J) hinv route11r127779 (by decide +kernel)

/-- Row (2,11), `t = 127860 + 177147z`: buyer `150829887250 + 208971104256z`. -/
def route11r127860 : Chain :=
  ⟨⟨150829887250, 208971104256⟩, 17,
    [⟨⟨41849936020, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨26483162644, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨55799914699, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨119174231899, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r127860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150829887250 208971104256 :=
  path (face J) hinv route11r127860 (by decide +kernel)

/-- Row (2,11), `t = 127932 + 177147z`: buyer `150914821906 + 208971104256z`. -/
def route11r127932 : Chain :=
  ⟨⟨150914821906, 208971104256⟩, 17,
    [⟨⟨23553845083, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨33536627083, 46438023168⟩, false, 18, 18⟩,
     ⟨⟨125620507099, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨55831336507, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r127932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 150914821906 208971104256 :=
  path (face J) hinv route11r127932 (by decide +kernel)

/-- Row (2,11), `t = 128104 + 177147z`: buyer `151117721362 + 208971104256z`. -/
def route11r128104 : Chain :=
  ⟨⟨151117721362, 208971104256⟩, 17,
    [⟨⟨106134805675, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨147575899, 204073344⟩, false, 7, 7⟩,
     ⟨⟨2620612468, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨13976599924, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r128104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151117721362 208971104256 :=
  path (face J) hinv route11r128104 (by decide +kernel)

/-- Row (2,11), `t = 128202 + 177147z`: buyer `151233326866 + 208971104256z`. -/
def route11r128202 : Chain :=
  ⟨⟨151233326866, 208971104256⟩, 17,
    [⟨⟨55949168242, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14936624875, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨70810666075, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r128202_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151233326866 208971104256 :=
  path (face J) hinv route11r128202 (by decide +kernel)

/-- Row (2,11), `t = 128236 + 177147z`: buyer `151273434898 + 208971104256z`. -/
def route11r128236 : Chain :=
  ⟨⟨151273434898, 208971104256⟩, 17,
    [⟨⟨44821758475, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨31479753547, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨111928012660, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r128236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151273434898 208971104256 :=
  path (face J) hinv route11r128236 (by decide +kernel)

/-- Row (2,11), `t = 128259 + 177147z`: buyer `151300566802 + 208971104256z`. -/
def route11r128259 : Chain :=
  ⟨⟨151300566802, 208971104256⟩, 17,
    [⟨⟨44829797554, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨55974043819, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨41980532914, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨111948087700, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r128259_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151300566802 208971104256 :=
  path (face J) hinv route11r128259 (by decide +kernel)

/-- Row (2,11), `t = 128276 + 177147z`: buyer `151320620818 + 208971104256z`. -/
def route11r128276 : Chain :=
  ⟨⟨151320620818, 208971104256⟩, 17,
    [⟨⟨13995365716, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨6997683988, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨31489572628, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨33626804626, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r128276_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151320620818 208971104256 :=
  path (face J) hinv route11r128276 (by decide +kernel)

/-- Row (2,11), `t = 128321 + 177147z`: buyer `151373704978 + 208971104256z`. -/
def route11r128321 : Chain :=
  ⟨⟨151373704978, 208971104256⟩, 17,
    [⟨⟨12614475412, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨14000275378, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨7875154900, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨33638601106, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r128321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151373704978 208971104256 :=
  path (face J) hinv route11r128321 (by decide +kernel)

/-- Row (2,11), `t = 128374 + 177147z`: buyer `151436226322 + 208971104256z`. -/
def route11r128374 : Chain :=
  ⟨⟨151436226322, 208971104256⟩, 17,
    [⟨⟨19942219099, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨5908805659, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨47270445364, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨112048462891, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r128374_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151436226322 208971104256 :=
  path (face J) hinv route11r128374 (by decide +kernel)

/-- Row (2,11), `t = 128427 + 177147z`: buyer `151498747666 + 208971104256z`. -/
def route11r128427 : Chain :=
  ⟨⟨151498747666, 208971104256⟩, 17,
    [⟨⟨28023680683, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨53201206315, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨53201206036, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨28023680692, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨119702714203, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r128427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151498747666 208971104256 :=
  path (face J) hinv route11r128427 (by decide +kernel)

/-- Row (2,11), `t = 128455 + 177147z`: buyer `151531777810 + 208971104256z`. -/
def route11r128455 : Chain :=
  ⟨⟨151531777810, 208971104256⟩, 17,
    [⟨⟨13303201339, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨84089371348, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨246355579, 339738624⟩, true, 22, 22⟩,
     ⟨⟨56059580971, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r128455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151531777810 208971104256 :=
  path (face J) hinv route11r128455 (by decide +kernel)

/-- Row (2,11), `t = 128545 + 177147z`: buyer `151637946130 + 208971104256z`. -/
def route11r128545 : Chain :=
  ⟨⟨151637946130, 208971104256⟩, 17,
    [⟨⟨127944517042, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨126222430987, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨59906349172, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨10518535828, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨112197716443, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r128545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151637946130 208971104256 :=
  path (face J) hinv route11r128545 (by decide +kernel)

/-- Row (2,11), `t = 128608 + 177147z`: buyer `151712263954 + 208971104256z`. -/
def route11r128608 : Chain :=
  ⟨⟨151712263954, 208971104256⟩, 17,
    [⟨⟨112252704562, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨876974194, 1207959552⟩, true, 27, 27⟩,
     ⟨⟨28063176148, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r128608_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151712263954 208971104256 :=
  path (face J) hinv route11r128608 (by decide +kernel)

/-- Row (2,11), `t = 128650 + 177147z`: buyer `151761809170 + 208971104256z`. -/
def route11r128650 : Chain :=
  ⟨⟨151761809170, 208971104256⟩, 17,
    [⟨⟨29977641307, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨21054255634, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨2220566059, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨14036170420, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r128650_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151761809170 208971104256 :=
  path (face J) hinv route11r128650 (by decide +kernel)

/-- Row (2,11), `t = 128670 + 177147z`: buyer `151785402130 + 208971104256z`. -/
def route11r128670 : Chain :=
  ⟨⟨151785402130, 208971104256⟩, 17,
    [⟨⟨71069159476, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨5264382187, 7247757312⟩, false, 28, 28⟩,
     ⟨⟨112306819915, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r128670_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151785402130 208971104256 :=
  path (face J) hinv route11r128670 (by decide +kernel)

/-- Row (2,11), `t = 128693 + 177147z`: buyer `151812534034 + 208971104256z`. -/
def route11r128693 : Chain :=
  ⟨⟨151812534034, 208971104256⟩, 17,
    [⟨⟨12651044500, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨112326894955, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r128693_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 151812534034 208971104256 :=
  path (face J) hinv route11r128693 (by decide +kernel)

/-- Row (2,11), `t = 128860 + 177147z`: buyer `152009535250 + 208971104256z`. -/
def route11r128860 : Chain :=
  ⟨⟨152009535250, 208971104256⟩, 17,
    [⟨⟨71174103355, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨2965587643, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨56236328596, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r128860_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152009535250 208971104256 :=
  path (face J) hinv route11r128860 (by decide +kernel)

/-- Row (2,11), `t = 128932 + 177147z`: buyer `152094469906 + 208971104256z`. -/
def route11r128932 : Chain :=
  ⟨⟨152094469906, 208971104256⟩, 17,
    [⟨⟨56267750395, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r128932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152094469906 208971104256 :=
  path (face J) hinv route11r128932 (by decide +kernel)

/-- Row (2,11), `t = 129179 + 177147z`: buyer `152385842962 + 208971104256z`. -/
def route11r129179 : Chain :=
  ⟨⟨152385842962, 208971104256⟩, 17,
    [⟨⟨67727041300, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨15855621940, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨56375544628, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r129179_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152385842962 208971104256 :=
  path (face J) hinv route11r129179 (by decide +kernel)

/-- Row (2,11), `t = 129274 + 177147z`: buyer `152497909522 + 208971104256z`. -/
def route11r129274 : Chain :=
  ⟨⟨152497909522, 208971104256⟩, 17,
    [⟨⟨71402770603, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨126938258866, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨14104250866, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨56417003947, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r129274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152497909522 208971104256 :=
  path (face J) hinv route11r129274 (by decide +kernel)

/-- Row (2,11), `t = 129301 + 177147z`: buyer `152529760018 + 208971104256z`. -/
def route11r129301 : Chain :=
  ⟨⟨152529760018, 208971104256⟩, 17,
    [⟨⟨28214393554, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14107196818, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨31741192756, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨142835367403, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r129301_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152529760018 208971104256 :=
  path (face J) hinv route11r129301 (by decide +kernel)

/-- Row (2,11), `t = 129418 + 177147z`: buyer `152667778834 + 208971104256z`. -/
def route11r129418 : Chain :=
  ⟨⟨152667778834, 208971104256⟩, 17,
    [⟨⟨28239923764, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨112959694612, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨13402932571, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨42359885659, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r129418_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152667778834 208971104256 :=
  path (face J) hinv route11r129418 (by decide +kernel)

/-- Row (2,11), `t = 129427 + 177147z`: buyer `152678395666 + 208971104256z`. -/
def route11r129427 : Chain :=
  ⟨⟨152678395666, 208971104256⟩, 17,
    [⟨⟨120634781716, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨15886061812, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨28241887636, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r129427_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152678395666 208971104256 :=
  path (face J) hinv route11r129427 (by decide +kernel)

/-- Row (2,11), `t = 129452 + 177147z`: buyer `152707886866 + 208971104256z`. -/
def route11r129452 : Chain :=
  ⟨⟨152707886866, 208971104256⟩, 17,
    [⟨⟨31778260660, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨56494685620, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r129452_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152707886866 208971104256 :=
  path (face J) hinv route11r129452 (by decide +kernel)

/-- Row (2,11), `t = 129489 + 177147z`: buyer `152751533842 + 208971104256z`. -/
def route11r129489 : Chain :=
  ⟨⟨152751533842, 208971104256⟩, 17,
    [⟨⟨47681015275, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨45259713739, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨113021665867, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r129489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152751533842 208971104256 :=
  path (face J) hinv route11r129489 (by decide +kernel)

/-- Row (2,11), `t = 129525 + 177147z`: buyer `152794001170 + 208971104256z`. -/
def route11r129525 : Chain :=
  ⟨⟨152794001170, 208971104256⟩, 17,
    [⟨⟨17885351755, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨28263271915, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r129525_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152794001170 208971104256 :=
  path (face J) hinv route11r129525 (by decide +kernel)

/-- Row (2,11), `t = 129577 + 177147z`: buyer `152855342866 + 208971104256z`. -/
def route11r129577 : Chain :=
  ⟨⟨152855342866, 208971104256⟩, 17,
    [⟨⟨40258197298, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨28274618674, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨127235784052, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r129577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152855342866 208971104256 :=
  path (face J) hinv route11r129577 (by decide +kernel)

/-- Row (2,11), `t = 129578 + 177147z`: buyer `152856522514 + 208971104256z`. -/
def route11r129578 : Chain :=
  ⟨⟨152856522514, 208971104256⟩, 17,
    [⟨⟨12738043540, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨56549673748, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨113099347540, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r129578_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 152856522514 208971104256 :=
  path (face J) hinv route11r129578 (by decide +kernel)

/-- Row (2,11), `t = 129779 + 177147z`: buyer `153093631762 + 208971104256z`. -/
def route11r129779 : Chain :=
  ⟨⟨153093631762, 208971104256⟩, 17,
    [⟨⟨12757802644, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨28318696507, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨23893900210, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨2240053012, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨945022411, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨34020807058, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r129779_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153093631762 208971104256 :=
  path (face J) hinv route11r129779 (by decide +kernel)

/-- Row (2,11), `t = 129952 + 177147z`: buyer `153297710866 + 208971104256z`. -/
def route11r129952 : Chain :=
  ⟨⟨153297710866, 208971104256⟩, 17,
    [⟨⟨35888627314, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5046838219, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨113425785163, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨56712892564, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r129952_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153297710866 208971104256 :=
  path (face J) hinv route11r129952 (by decide +kernel)

/-- Row (2,11), `t = 129975 + 177147z`: buyer `153324842770 + 208971104256z`. -/
def route11r129975 : Chain :=
  ⟨⟨153324842770, 208971104256⟩, 17,
    [⟨⟨7090366258, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨11964993076, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨71789958388, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r129975_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153324842770 208971104256 :=
  path (face J) hinv route11r129975 (by decide +kernel)

/-- Row (2,11), `t = 130012 + 177147z`: buyer `153368489746 + 208971104256z`. -/
def route11r130012 : Chain :=
  ⟨⟨153368489746, 208971104256⟩, 17,
    [⟨⟨80786694187, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2992099762, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨3989466379, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨113478154795, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r130012_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153368489746 208971104256 :=
  path (face J) hinv route11r130012 (by decide +kernel)

/-- Row (2,11), `t = 130049 + 177147z`: buyer `153412136722 + 208971104256z`. -/
def route11r130049 : Chain :=
  ⟨⟨153412136722, 208971104256⟩, 17,
    [⟨⟨12784344724, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨143661662740, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨113510449684, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨47887220980, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨34091585938, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r130049_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153412136722 208971104256 :=
  path (face J) hinv route11r130049 (by decide +kernel)

/-- Row (2,11), `t = 130124 + 177147z`: buyer `153500610322 + 208971104256z`. -/
def route11r130124 : Chain :=
  ⟨⟨153500610322, 208971104256⟩, 17,
    [⟨⟨129516139954, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨113575911499, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8984032084, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨113575911508, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r130124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153500610322 208971104256 :=
  path (face J) hinv route11r130124 (by decide +kernel)

/-- Row (2,11), `t = 130246 + 177147z`: buyer `153644527378 + 208971104256z`. -/
def route11r130246 : Chain :=
  ⟨⟨153644527378, 208971104256⟩, 17,
    [⟨⟨129637569970, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨127892696050, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨14210299540, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨83263474, 113246208⟩, true, 22, 22⟩,
     ⟨⟨28420599124, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r130246_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153644527378 208971104256 :=
  path (face J) hinv route11r130246 (by decide +kernel)

/-- Row (2,11), `t = 130344 + 177147z`: buyer `153760132882 + 208971104256z`. -/
def route11r130344 : Chain :=
  ⟨⟨153760132882, 208971104256⟩, 17,
    [⟨⟨63994462642, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨85325951602, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨113767933618, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r130344_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153760132882 208971104256 :=
  path (face J) hinv route11r130344 (by decide +kernel)

/-- Row (2,11), `t = 130386 + 177147z`: buyer `153809678098 + 208971104256z`. -/
def route11r130386 : Chain :=
  ⟨⟨153809678098, 208971104256⟩, 17,
    [⟨⟨56902296178, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨9002121076, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨14225574187, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨21338360875, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨72016968619, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r130386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153809678098 208971104256 :=
  path (face J) hinv route11r130386 (by decide +kernel)

/-- Row (2,11), `t = 130498 + 177147z`: buyer `153941798674 + 208971104256z`. -/
def route11r130498 : Chain :=
  ⟨⟨153941798674, 208971104256⟩, 17,
    [⟨⟨72078830290, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨13514780692, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨56951174548, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r130498_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 153941798674 208971104256 :=
  path (face J) hinv route11r130498 (by decide +kernel)

/-- Row (2,11), `t = 130570 + 177147z`: buyer `154026733330 + 208971104256z`. -/
def route11r130570 : Chain :=
  ⟨⟨154026733330, 208971104256⟩, 17,
    [⟨⟨129960056242, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨20283355828, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨85473893908, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨56982596347, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r130570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154026733330 208971104256 :=
  path (face J) hinv route11r130570 (by decide +kernel)

/-- Row (2,11), `t = 130647 + 177147z`: buyer `154117566226 + 208971104256z`. -/
def route11r130647 : Chain :=
  ⟨⟨154117566226, 208971104256⟩, 17,
    [⟨⟨130036696498, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨60885952084, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨7127024779, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨114032400436, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r130647_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154117566226 208971104256 :=
  path (face J) hinv route11r130647 (by decide +kernel)

/-- Row (2,11), `t = 130920 + 177147z`: buyer `154439610130 + 208971104256z`. -/
def route11r130920 : Chain :=
  ⟨⟨154439610130, 208971104256⟩, 17,
    [⟨⟨40675452859, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨45759884491, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨32138629435, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨114270682420, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r130920_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154439610130 208971104256 :=
  path (face J) hinv route11r130920 (by decide +kernel)

/-- Row (2,11), `t = 130938 + 177147z`: buyer `154460843794 + 208971104256z`. -/
def route11r130938 : Chain :=
  ⟨⟨154460843794, 208971104256⟩, 17,
    [⟨⟨130326336946, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨27120696850, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨14285799163, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨122043135835, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r130938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154460843794 208971104256 :=
  path (face J) hinv route11r130938 (by decide +kernel)

/-- Row (2,11), `t = 131113 + 177147z`: buyer `154667282194 + 208971104256z`. -/
def route11r131113 : Chain :=
  ⟨⟨154667282194, 208971104256⟩, 17,
    [⟨⟨14304892267, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨21457338427, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨5728417867, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨32186007316, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨48279011419, 65229815808⟩, true, 28, 28⟩], 17⟩

theorem row11r131113_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154667282194 208971104256 :=
  path (face J) hinv route11r131113 (by decide +kernel)

/-- Row (2,11), `t = 131193 + 177147z`: buyer `154761654034 + 208971104256z`. -/
def route11r131193 : Chain :=
  ⟨⟨154761654034, 208971104256⟩, 17,
    [⟨⟨130580145586, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨114508964395, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨114508964404, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r131193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 154761654034 208971104256 :=
  path (face J) hinv route11r131193 (by decide +kernel)

/-- Row (2,11), `t = 131572 + 177147z`: buyer `155208740626 + 208971104256z`. -/
def route11r131572 : Chain :=
  ⟨⟨155208740626, 208971104256⟩, 17,
    [⟨⟨114839766091, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨48448026379, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10219505554, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨45987774994, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨81756044443, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r131572_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155208740626 208971104256 :=
  path (face J) hinv route11r131572 (by decide +kernel)

/-- Row (2,11), `t = 131604 + 177147z`: buyer `155246489362 + 208971104256z`. -/
def route11r131604 : Chain :=
  ⟨⟨155246489362, 208971104256⟩, 17,
    [⟨⟨18172428562, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨15332986603, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨114867696619, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r131604_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155246489362 208971104256 :=
  path (face J) hinv route11r131604 (by decide +kernel)

/-- Row (2,11), `t = 131686 + 177147z`: buyer `155343220498 + 208971104256z`. -/
def route11r131686 : Chain :=
  ⟨⟨155343220498, 208971104256⟩, 17,
    [⟨⟨131070842290, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨40913440786, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨36367502770, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨114939268498, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r131686_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155343220498 208971104256 :=
  path (face J) hinv route11r131686 (by decide +kernel)

/-- Row (2,11), `t = 131775 + 177147z`: buyer `155448209170 + 208971104256z`. -/
def route11r131775 : Chain :=
  ⟨⟨155448209170, 208971104256⟩, 17,
    [⟨⟨115016950171, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r131775_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155448209170 208971104256 :=
  path (face J) hinv route11r131775 (by decide +kernel)

/-- Row (2,11), `t = 131803 + 177147z`: buyer `155481239314 + 208971104256z`. -/
def route11r131803 : Chain :=
  ⟨⟨155481239314, 208971104256⟩, 17,
    [⟨⟨122849374267, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨27299860948, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨7190086834, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨57520694674, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r131803_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155481239314 208971104256 :=
  path (face J) hinv route11r131803 (by decide +kernel)

/-- Row (2,11), `t = 131959 + 177147z`: buyer `155665264402 + 208971104256z`. -/
def route11r131959 : Chain :=
  ⟨⟨155665264402, 208971104256⟩, 17,
    [⟨⟨30748694203, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨64787372146, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨115177550482, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r131959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155665264402 208971104256 :=
  path (face J) hinv route11r131959 (by decide +kernel)

/-- Row (2,11), `t = 131966 + 177147z`: buyer `155673521938 + 208971104256z`. -/
def route11r131966 : Chain :=
  ⟨⟨155673521938, 208971104256⟩, 17,
    [⟨⟨43193872594, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨115183660276, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨34594115986, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r131966_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155673521938 208971104256 :=
  path (face J) hinv route11r131966 (by decide +kernel)

/-- Row (2,11), `t = 132009 + 177147z`: buyer `155724246802 + 208971104256z`. -/
def route11r132009 : Chain :=
  ⟨⟨155724246802, 208971104256⟩, 17,
    [⟨⟨14402648980, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨569636020, 764411904⟩, false, 20, 20⟩,
     ⟨⟨54685057906, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨41013793396, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r132009_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155724246802 208971104256 :=
  path (face J) hinv route11r132009 (by decide +kernel)

/-- Row (2,11), `t = 132037 + 177147z`: buyer `155757276946 + 208971104256z`. -/
def route11r132037 : Chain :=
  ⟨⟨155757276946, 208971104256⟩, 17,
    [⟨⟨48619250587, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨10804277908, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨28811407762, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r132037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155757276946 208971104256 :=
  path (face J) hinv route11r132037 (by decide +kernel)

/-- Row (2,11), `t = 132150 + 177147z`: buyer `155890577170 + 208971104256z`. -/
def route11r132150 : Chain :=
  ⟨⟨155890577170, 208971104256⟩, 17,
    [⟨⟨131532674482, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨72991289899, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨24330429874, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨30793200427, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨115344260587, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r132150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 155890577170 208971104256 :=
  path (face J) hinv route11r132150 (by decide +kernel)

/-- Row (2,11), `t = 132262 + 177147z`: buyer `156022697746 + 208971104256z`. -/
def route11r132262 : Chain :=
  ⟨⟨156022697746, 208971104256⟩, 17,
    [⟨⟨131644151218, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨115442017291, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨115442017300, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r132262_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156022697746 208971104256 :=
  path (face J) hinv route11r132262 (by decide +kernel)

/-- Row (2,11), `t = 132505 + 177147z`: buyer `156309352210 + 208971104256z`. -/
def route11r132505 : Chain :=
  ⟨⟨156309352210, 208971104256⟩, 17,
    [⟨⟨123503685652, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨9148421170, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨14456764306, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r132505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156309352210 208971104256 :=
  path (face J) hinv route11r132505 (by decide +kernel)

/-- Row (2,11), `t = 132622 + 177147z`: buyer `156447371026 + 208971104256z`. -/
def route11r132622 : Chain :=
  ⟨⟨156447371026, 208971104256⟩, 17,
    [⟨⟨82408491730, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨904345579, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨1287632683, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨57878117650, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r132622_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156447371026 208971104256 :=
  path (face J) hinv route11r132622 (by decide +kernel)

/-- Row (2,11), `t = 132778 + 177147z`: buyer `156631396114 + 208971104256z`. -/
def route11r132778 : Chain :=
  ⟨⟨156631396114, 208971104256⟩, 17,
    [⟨⟨92818605106, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨14486549419, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨254646379, 339738624⟩, false, 22, 22⟩,
     ⟨⟨115892396434, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r132778_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156631396114 208971104256 :=
  path (face J) hinv route11r132778 (by decide +kernel)

/-- Row (2,11), `t = 132895 + 177147z`: buyer `156769414930 + 208971104256z`. -/
def route11r132895 : Chain :=
  ⟨⟨156769414930, 208971104256⟩, 17,
    [⟨⟨123867192043, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨21748971988, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨24467593492, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨57997258642, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r132895_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156769414930 208971104256 :=
  path (face J) hinv route11r132895 (by decide +kernel)

/-- Row (2,11), `t = 133044 + 177147z`: buyer `156945182482 + 208971104256z`. -/
def route11r133044 : Chain :=
  ⟨⟨156945182482, 208971104256⟩, 17,
    [⟨⟨73485078580, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨58062284299, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨24495026194, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r133044_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156945182482 208971104256 :=
  path (face J) hinv route11r133044 (by decide +kernel)

/-- Row (2,11), `t = 133051 + 177147z`: buyer `156953440018 + 208971104256z`. -/
def route11r133051 : Chain :=
  ⟨⟨156953440018, 208971104256⟩, 17,
    [⟨⟨132429465010, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨43549004404, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨116130678418, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r133051_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 156953440018 208971104256 :=
  path (face J) hinv route11r133051 (by decide +kernel)

/-- Row (2,11), `t = 133219 + 177147z`: buyer `157151620882 + 208971104256z`. -/
def route11r133219 : Chain :=
  ⟨⟨157151620882, 208971104256⟩, 17,
    [⟨⟨65405988820, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨116277313483, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r133219_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157151620882 208971104256 :=
  path (face J) hinv route11r133219 (by decide +kernel)

/-- Row (2,11), `t = 133248 + 177147z`: buyer `157185830674 + 208971104256z`. -/
def route11r133248 : Chain :=
  ⟨⟨157185830674, 208971104256⟩, 17,
    [⟨⟨58151312731, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18399438811, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨3066573106, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨55198316395, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r133248_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157185830674 208971104256 :=
  path (face J) hinv route11r133248 (by decide +kernel)

/-- Row (2,11), `t = 133505 + 177147z`: buyer `157489000210 + 208971104256z`. -/
def route11r133505 : Chain :=
  ⟨⟨157489000210, 208971104256⟩, 17,
    [⟨⟨116526942226, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨34997555602, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r133505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157489000210 208971104256 :=
  path (face J) hinv route11r133505 (by decide +kernel)

/-- Row (2,11), `t = 133519 + 177147z`: buyer `157505515282 + 208971104256z`. -/
def route11r133519 : Chain :=
  ⟨⟨157505515282, 208971104256⟩, 17,
    [⟨⟨132895278514, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨29134790452, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨682846651, 905969664⟩, false, 25, 25⟩,
     ⟨⟨43702185682, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r133519_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157505515282 208971104256 :=
  path (face J) hinv route11r133519 (by decide +kernel)

/-- Row (2,11), `t = 133527 + 177147z`: buyer `157514952466 + 208971104256z`. -/
def route11r133527 : Chain :=
  ⟨⟨157514952466, 208971104256⟩, 17,
    [⟨⟨27656946379, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨58273072219, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r133527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157514952466 208971104256 :=
  path (face J) hinv route11r133527 (by decide +kernel)

/-- Row (2,11), `t = 133597 + 177147z`: buyer `157597527826 + 208971104256z`. -/
def route11r133597 : Chain :=
  ⟨⟨157597527826, 208971104256⟩, 17,
    [⟨⟨110685780820, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨87455432107, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨14575905298, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r133597_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157597527826 208971104256 :=
  path (face J) hinv route11r133597 (by decide +kernel)

/-- Row (2,11), `t = 133666 + 177147z`: buyer `157678923538 + 208971104256z`. -/
def route11r133666 : Chain :=
  ⟨⟨157678923538, 208971104256⟩, 17,
    [⟨⟨133041591730, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨110742947659, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨24609543931, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨29166866875, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r133666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157678923538 208971104256 :=
  path (face J) hinv route11r133666 (by decide +kernel)

/-- Row (2,11), `t = 133710 + 177147z`: buyer `157730828050 + 208971104256z`. -/
def route11r133710 : Chain :=
  ⟨⟨157730828050, 208971104256⟩, 17,
    [⟨⟨116705871892, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41542275700, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r133710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157730828050 208971104256 :=
  path (face J) hinv route11r133710 (by decide +kernel)

/-- Row (2,11), `t = 133786 + 177147z`: buyer `157820481298 + 208971104256z`. -/
def route11r133786 : Chain :=
  ⟨⟨157820481298, 208971104256⟩, 17,
    [⟨⟨49263274738, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨29193051700, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨912282868, 1207959552⟩, false, 27, 27⟩,
     ⟨⟨98526549682, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨43789577563, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r133786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157820481298 208971104256 :=
  path (face J) hinv route11r133786 (by decide +kernel)

/-- Row (2,11), `t = 133788 + 177147z`: buyer `157822840594 + 208971104256z`. -/
def route11r133788 : Chain :=
  ⟨⟨157822840594, 208971104256⟩, 17,
    [⟨⟨98528022388, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨29193487858, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨116773952491, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r133788_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157822840594 208971104256 :=
  path (face J) hinv route11r133788 (by decide +kernel)

/-- Row (2,11), `t = 133909 + 177147z`: buyer `157965578002 + 208971104256z`. -/
def route11r133909 : Chain :=
  ⟨⟨157965578002, 208971104256⟩, 17,
    [⟨⟨124812308539, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨58439782324, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10957459186, 14495514624⟩, false, 29, 29⟩], 17⟩

theorem row11r133909_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 157965578002 208971104256 :=
  path (face J) hinv route11r133909 (by decide +kernel)

/-- Row (2,11), `t = 133961 + 177147z`: buyer `158026919698 + 208971104256z`. -/
def route11r133961 : Chain :=
  ⟨⟨158026919698, 208971104256⟩, 17,
    [⟨⟨13168909972, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨6936709780, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨58462475851, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨65770285330, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r133961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158026919698 208971104256 :=
  path (face J) hinv route11r133961 (by decide +kernel)

/-- Row (2,11), `t = 134061 + 177147z`: buyer `158144884498 + 208971104256z`. -/
def route11r134061 : Chain :=
  ⟨⟨158144884498, 208971104256⟩, 17,
    [⟨⟨75057044788, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨41651327602, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨117012234475, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r134061_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158144884498 208971104256 :=
  path (face J) hinv route11r134061 (by decide +kernel)

/-- Row (2,11), `t = 134260 + 177147z`: buyer `158379634450 + 208971104256z`. -/
def route11r134260 : Chain :=
  ⟨⟨158379634450, 208971104256⟩, 17,
    [⟨⟨13904384914, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨7821216523, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨49437813106, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨58592963602, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r134260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158379634450 208971104256 :=
  path (face J) hinv route11r134260 (by decide +kernel)

/-- Row (2,11), `t = 134349 + 177147z`: buyer `158484623122 + 208971104256z`. -/
def route11r134349 : Chain :=
  ⟨⟨158484623122, 208971104256⟩, 17,
    [⟨⟨133721400754, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨58631804434, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5496731659, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨43973853355, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨74205877492, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r134349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158484623122 208971104256 :=
  path (face J) hinv route11r134349 (by decide +kernel)

/-- Row (2,11), `t = 134392 + 177147z`: buyer `158535347986 + 208971104256z`. -/
def route11r134392 : Chain :=
  ⟨⟨158535347986, 208971104256⟩, 17,
    [⟨⟨46973436427, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨3914453035, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨58650570235, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r134392_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158535347986 208971104256 :=
  path (face J) hinv route11r134392 (by decide +kernel)

/-- Row (2,11), `t = 134547 + 177147z`: buyer `158718193426 + 208971104256z`. -/
def route11r134547 : Chain :=
  ⟨⟨158718193426, 208971104256⟩, 17,
    [⟨⟨75329142580, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨41802322546, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨154998235, 204073344⟩, false, 7, 7⟩,
     ⟨⟨22019330260, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨58718214388, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r134547_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158718193426 208971104256 :=
  path (face J) hinv route11r134547 (by decide +kernel)

/-- Row (2,11), `t = 134584 + 177147z`: buyer `158761840402 + 208971104256z`. -/
def route11r134584 : Chain :=
  ⟨⟨158761840402, 208971104256⟩, 17,
    [⟨⟨66076156891, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨117468723403, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r134584_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158761840402 208971104256 :=
  path (face J) hinv route11r134584 (by decide +kernel)

/-- Row (2,11), `t = 134758 + 177147z`: buyer `158967099154 + 208971104256z`. -/
def route11r134758 : Chain :=
  ⟨⟨158967099154, 208971104256⟩, 17,
    [⟨⟨132323169835, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨490639195, 644972544⟩, true, 15, 15⟩,
     ⟨⟨29405148859, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r134758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 158967099154 208971104256 :=
  path (face J) hinv route11r134758 (by decide +kernel)

/-- Row (2,11), `t = 134820 + 177147z`: buyer `159040237330 + 208971104256z`. -/
def route11r134820 : Chain :=
  ⟨⟨159040237330, 208971104256⟩, 17,
    [⟨⟨111699041851, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨1745297524, 2293235712⟩, true, 20, 20⟩,
     ⟨⟨83774281492, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨58837355380, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r134820_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159040237330 208971104256 :=
  path (face J) hinv route11r134820 (by decide +kernel)

/-- Row (2,11), `t = 134837 + 177147z`: buyer `159060291346 + 208971104256z`. -/
def route11r134837 : Chain :=
  ⟨⟨159060291346, 208971104256⟩, 17,
    [⟨⟨13255024276, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨117689548843, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨58844774386, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨14711193460, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨35346731410, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r134837_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159060291346 208971104256 :=
  path (face J) hinv route11r134837 (by decide +kernel)

/-- Row (2,11), `t = 134839 + 177147z`: buyer `159062650642 + 208971104256z`. -/
def route11r134839 : Chain :=
  ⟨⟨159062650642, 208971104256⟩, 17,
    [⟨⟨148953044530, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨55857391732, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨58845647323, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12412753714, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨99302029723, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r134839_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159062650642 208971104256 :=
  path (face J) hinv route11r134839 (by decide +kernel)

/-- Row (2,11), `t = 135033 + 177147z`: buyer `159291502354 + 208971104256z`. -/
def route11r135033 : Chain :=
  ⟨⟨159291502354, 208971104256⟩, 17,
    [⟨⟨111875513275, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨88395467275, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨58930311538, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r135033_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159291502354 208971104256 :=
  path (face J) hinv route11r135033 (by decide +kernel)

/-- Row (2,11), `t = 135130 + 177147z`: buyer `159405928210 + 208971104256z`. -/
def route11r135130 : Chain :=
  ⟨⟨159405928210, 208971104256⟩, 17,
    [⟨⟨31487590747, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨58972643668, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨345542770, 452984832⟩, true, 24, 24⟩,
     ⟨⟨117945287371, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r135130_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159405928210 208971104256 :=
  path (face J) hinv route11r135130 (by decide +kernel)

/-- Row (2,11), `t = 135136 + 177147z`: buyer `159413006098 + 208971104256z`. -/
def route11r135136 : Chain :=
  ⟨⟨159413006098, 208971104256⟩, 17,
    [⟨⟨134504723890, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨58975262164, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14743815508, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨66347169940, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r135136_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159413006098 208971104256 :=
  path (face J) hinv route11r135136 (by decide +kernel)

/-- Row (2,11), `t = 135231 + 177147z`: buyer `159525072658 + 208971104256z`. -/
def route11r135231 : Chain :=
  ⟨⟨159525072658, 208971104256⟩, 17,
    [⟨⟨134599280050, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨59016721483, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨44262541108, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨74693038123, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨126044501851, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r135231_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159525072658 208971104256 :=
  path (face J) hinv route11r135231 (by decide +kernel)

/-- Row (2,11), `t = 135435 + 177147z`: buyer `159765720850 + 208971104256z`. -/
def route11r135435 : Chain :=
  ⟨⟨159765720850, 208971104256⟩, 17,
    [⟨⟨59105749906, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨12467619019, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨56104286059, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r135435_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159765720850 208971104256 :=
  path (face J) hinv route11r135435 (by decide +kernel)

/-- Row (2,11), `t = 135438 + 177147z`: buyer `159769259794 + 208971104256z`. -/
def route11r135438 : Chain :=
  ⟨⟨159769259794, 208971104256⟩, 17,
    [⟨⟨84158293195, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨59107059154, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨59107059163, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r135438_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159769259794 208971104256 :=
  path (face J) hinv route11r135438 (by decide +kernel)

/-- Row (2,11), `t = 135577 + 177147z`: buyer `159933230866 + 208971104256z`. -/
def route11r135577 : Chain :=
  ⟨⟨159933230866, 208971104256⟩, 17,
    [⟨⟨134943663538, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21061166203, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨780043186, 1019215872⟩, true, 22, 22⟩,
     ⟨⟨24961382164, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨37442073259, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨29583860347, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r135577_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159933230866 208971104256 :=
  path (face J) hinv route11r135577 (by decide +kernel)

/-- Row (2,11), `t = 135579 + 177147z`: buyer `159935590162 + 208971104256z`. -/
def route11r135579 : Chain :=
  ⟨⟨159935590162, 208971104256⟩, 17,
    [⟨⟨134945654194, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨112327876756, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨74885251186, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨59168593522, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r135579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 159935590162 208971104256 :=
  path (face J) hinv route11r135579 (by decide +kernel)

/-- Row (2,11), `t = 135852 + 177147z`: buyer `160257634066 + 208971104256z`. -/
def route11r135852 : Chain :=
  ⟨⟨160257634066, 208971104256⟩, 17,
    [⟨⟨66698701300, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨2967733963, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨59287734514, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r135852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160257634066 208971104256 :=
  path (face J) hinv route11r135852 (by decide +kernel)

/-- Row (2,11), `t = 135946 + 177147z`: buyer `160368520978 + 208971104256z`. -/
def route11r135946 : Chain :=
  ⟨⟨160368520978, 208971104256⟩, 17,
    [⟨⟨56315968939, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨33372426034, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨29664378802, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨118657514836, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨84473953435, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r135946_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160368520978 208971104256 :=
  path (face J) hinv route11r135946 (by decide +kernel)

/-- Row (2,11), `t = 136123 + 177147z`: buyer `160577318674 + 208971104256z`. -/
def route11r136123 : Chain :=
  ⟨⟨160577318674, 208971104256⟩, 17,
    [⟨⟨133663505995, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨29703001339, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r136123_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160577318674 208971104256 :=
  path (face J) hinv route11r136123 (by decide +kernel)

/-- Row (2,11), `t = 136140 + 177147z`: buyer `160597372690 + 208971104256z`. -/
def route11r136140 : Chain :=
  ⟨⟨160597372690, 208971104256⟩, 17,
    [⟨⟨135504033202, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨118826843419, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨100260149140, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨42297250420, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r136140_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160597372690 208971104256 :=
  path (face J) hinv route11r136140 (by decide +kernel)

/-- Row (2,11), `t = 136257 + 177147z`: buyer `160735391506 + 208971104256z`. -/
def route11r136257 : Chain :=
  ⟨⟨160735391506, 208971104256⟩, 17,
    [⟨⟨66897542386, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨127000803124, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨112889602900, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨3527800084, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨59464482139, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r136257_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160735391506 208971104256 :=
  path (face J) hinv route11r136257 (by decide +kernel)

/-- Row (2,11), `t = 136347 + 177147z`: buyer `160841559826 + 208971104256z`. -/
def route11r136347 : Chain :=
  ⟨⟨160841559826, 208971104256⟩, 17,
    [⟨⟨135710066098, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨33927516523, 44079842304⟩, false, 10, 10⟩,
     ⟨⟨119007518770, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨119007518779, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r136347_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160841559826 208971104256 :=
  path (face J) hinv route11r136347 (by decide +kernel)

/-- Row (2,11), `t = 136446 + 177147z`: buyer `160958344978 + 208971104256z`. -/
def route11r136446 : Chain :=
  ⟨⟨160958344978, 208971104256⟩, 17,
    [⟨⟨89320446523, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨59546964331, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨3721685275, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨12560687794, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨127176963931, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r136446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 160958344978 208971104256 :=
  path (face J) hinv route11r136446 (by decide +kernel)

/-- Row (2,11), `t = 136669 + 177147z`: buyer `161221406482 + 208971104256z`. -/
def route11r136669 : Chain :=
  ⟨⟨161221406482, 208971104256⟩, 17,
    [⟨⟨31846203739, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨89466426955, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨8387477515, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨50324864788, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨28307736667, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨29822142331, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r136669_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161221406482 208971104256 :=
  path (face J) hinv route11r136669 (by decide +kernel)

/-- Row (2,11), `t = 136717 + 177147z`: buyer `161278029586 + 208971104256z`. -/
def route11r136717 : Chain :=
  ⟨⟨161278029586, 208971104256⟩, 17,
    [⟨⟨75513809899, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨50342539924, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨44748924427, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨7458154066, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r136717_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161278029586 208971104256 :=
  path (face J) hinv route11r136717 (by decide +kernel)

/-- Row (2,11), `t = 136834 + 177147z`: buyer `161416048402 + 208971104256z`. -/
def route11r136834 : Chain :=
  ⟨⟨161416048402, 208971104256⟩, 17,
    [⟨⟨136194790834, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨119432585899, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7464536722, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨119432585908, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r136834_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161416048402 208971104256 :=
  path (face J) hinv route11r136834 (by decide +kernel)

/-- Row (2,11), `t = 136896 + 177147z`: buyer `161489186578 + 208971104256z`. -/
def route11r136896 : Chain :=
  ⟨⟨161489186578, 208971104256⟩, 17,
    [⟨⟨85064262859, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨18903169522, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨29871675307, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r136896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161489186578 208971104256 :=
  path (face J) hinv route11r136896 (by decide +kernel)

/-- Row (2,11), `t = 136932 + 177147z`: buyer `161531653906 + 208971104256z`. -/
def route11r136932 : Chain :=
  ⟨⟨161531653906, 208971104256⟩, 17,
    [⟨⟨59759061499, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨18908140555, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨127629948763, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r136932_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161531653906 208971104256 :=
  path (face J) hinv route11r136932 (by decide +kernel)

/-- Row (2,11), `t = 137068 + 177147z`: buyer `161692086034 + 208971104256z`. -/
def route11r137068 : Chain :=
  ⟨⟨161692086034, 208971104256⟩, 17,
    [⟨⟨136427697586, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨29909206900, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨89727622066, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨134591431060, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r137068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161692086034 208971104256 :=
  path (face J) hinv route11r137068 (by decide +kernel)

/-- Row (2,11), `t = 137077 + 177147z`: buyer `161702702866 + 208971104256z`. -/
def route11r137077 : Chain :=
  ⟨⟨161702702866, 208971104256⟩, 17,
    [⟨⟨113568976459, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨15970637323, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨119644683058, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r137077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161702702866 208971104256 :=
  path (face J) hinv route11r137077 (by decide +kernel)

/-- Row (2,11), `t = 137193 + 177147z`: buyer `161839542034 + 208971104256z`. -/
def route11r137193 : Chain :=
  ⟨⟨161839542034, 208971104256⟩, 17,
    [⟨⟨119745931051, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2806545259, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨67357086292, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨134714172466, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r137193_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161839542034 208971104256 :=
  path (face J) hinv route11r137193 (by decide +kernel)

/-- Row (2,11), `t = 137252 + 177147z`: buyer `161909141266 + 208971104256z`. -/
def route11r137252 : Chain :=
  ⟨⟨161909141266, 208971104256⟩, 17,
    [⟨⟨71959618324, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨59898714004, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨29949356980, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r137252_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 161909141266 208971104256 :=
  path (face J) hinv route11r137252 (by decide +kernel)

/-- Row (2,11), `t = 137380 + 177147z`: buyer `162060136210 + 208971104256z`. -/
def route11r137380 : Chain :=
  ⟨⟨162060136210, 208971104256⟩, 17,
    [⟨⟨136738239922, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨56910006676, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨4742500555, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨119909149876, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r137380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162060136210 208971104256 :=
  path (face J) hinv route11r137380 (by decide +kernel)

/-- Row (2,11), `t = 137896 + 177147z`: buyer `162668834578 + 208971104256z`. -/
def route11r137896 : Chain :=
  ⟨⟨162668834578, 208971104256⟩, 17,
    [⟨⟨42842820619, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨120359529010, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r137896_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 162668834578 208971104256 :=
  path (face J) hinv route11r137896 (by decide +kernel)

/-- Row (2,11), `t = 138235 + 177147z`: buyer `163068735250 + 208971104256z`. -/
def route11r138235 : Chain :=
  ⟨⟨163068735250, 208971104256⟩, 17,
    [⟨⟨120655417627, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r138235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163068735250 208971104256 :=
  path (face J) hinv route11r138235 (by decide +kernel)

/-- Row (2,11), `t = 138493 + 177147z`: buyer `163373084434 + 208971104256z`. -/
def route11r138493 : Chain :=
  ⟨⟨163373084434, 208971104256⟩, 17,
    [⟨⟨67995341524, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨22665113812, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨152989518484, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨15110075899, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r138493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163373084434 208971104256 :=
  path (face J) hinv route11r138493 (by decide +kernel)

/-- Row (2,11), `t = 138570 + 177147z`: buyer `163463917330 + 208971104256z`. -/
def route11r138570 : Chain :=
  ⟨⟨163463917330, 208971104256⟩, 17,
    [⟨⟨60473907451, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15118476859, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨14350741723, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨43052225140, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r138570_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163463917330 208971104256 :=
  path (face J) hinv route11r138570 (by decide +kernel)

/-- Row (2,11), `t = 138725 + 177147z`: buyer `163646762770 + 208971104256z`. -/
def route11r138725 : Chain :=
  ⟨⟨163646762770, 208971104256⟩, 17,
    [⟨⟨60541551604, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨121083103243, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨60541551739, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨90812327572, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨36365947282, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r138725_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163646762770 208971104256 :=
  path (face J) hinv route11r138725 (by decide +kernel)

/-- Row (2,11), `t = 138840 + 177147z`: buyer `163782422290 + 208971104256z`. -/
def route11r138840 : Chain :=
  ⟨⟨163782422290, 208971104256⟩, 17,
    [⟨⟨86272222411, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨60591739186, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨38343210004, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨133136146, 169869312⟩, true, 21, 21⟩,
     ⟨⟨15147934804, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r138840_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 163782422290 208971104256 :=
  path (face J) hinv route11r138840 (by decide +kernel)

/-- Row (2,11), `t = 139200 + 177147z`: buyer `164207095570 + 208971104256z`. -/
def route11r139200 : Chain :=
  ⟨⟨164207095570, 208971104256⟩, 17,
    [⟨⟨86495918635, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨22780818100, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨121497696532, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨115327891540, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨129743877979, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r139200_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164207095570 208971104256 :=
  path (face J) hinv route11r139200 (by decide +kernel)

/-- Row (2,11), `t = 139309 + 177147z`: buyer `164335677202 + 208971104256z`. -/
def route11r139309 : Chain :=
  ⟨⟨164335677202, 208971104256⟩, 17,
    [⟨⟨129845473300, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨38472732820, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨45597312955, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨76945465108, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨60796417330, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r139309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164335677202 208971104256 :=
  path (face J) hinv route11r139309 (by decide +kernel)

/-- Row (2,11), `t = 139585 + 177147z`: buyer `164661260050 + 208971104256z`. -/
def route11r139585 : Chain :=
  ⟨⟨164661260050, 208971104256⟩, 17,
    [⟨⟨32525680987, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨68531475979, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨68531475988, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨15229216891, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r139585_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164661260050 208971104256 :=
  path (face J) hinv route11r139585 (by decide +kernel)

/-- Row (2,11), `t = 139591 + 177147z`: buyer `164668337938 + 208971104256z`. -/
def route11r139591 : Chain :=
  ⟨⟨164668337938, 208971104256⟩, 17,
    [⟨⟨57825918379, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨60919486066, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨10842359698, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨48790618642, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨86738877595, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r139591_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164668337938 208971104256 :=
  path (face J) hinv route11r139591 (by decide +kernel)

/-- Row (2,11), `t = 139628 + 177147z`: buyer `164711984914 + 208971104256z`. -/
def route11r139628 : Chain :=
  ⟨⟨164711984914, 208971104256⟩, 17,
    [⟨⟨73205326612, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨57841245739, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨60935633362, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r139628_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164711984914 208971104256 :=
  path (face J) hinv route11r139628 (by decide +kernel)

/-- Row (2,11), `t = 139659 + 177147z`: buyer `164748554002 + 208971104256z`. -/
def route11r139659 : Chain :=
  ⟨⟨164748554002, 208971104256⟩, 17,
    [⟨⟨25712927794, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨77138783956, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨25712927956, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨15237290548, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r139659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164748554002 208971104256 :=
  path (face J) hinv route11r139659 (by decide +kernel)

/-- Row (2,11), `t = 139768 + 177147z`: buyer `164877135634 + 208971104256z`. -/
def route11r139768 : Chain :=
  ⟨⟨164877135634, 208971104256⟩, 17,
    [⟨⟨115798482091, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨3812295700, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨121993462612, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r139768_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164877135634 208971104256 :=
  path (face J) hinv route11r139768 (by decide +kernel)

/-- Row (2,11), `t = 139804 + 177147z`: buyer `164919602962 + 208971104256z`. -/
def route11r139804 : Chain :=
  ⟨⟨164919602962, 208971104256⟩, 17,
    [⟨⟨139150914994, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨12869812027, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨2413089739, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨122024884411, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r139804_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 164919602962 208971104256 :=
  path (face J) hinv route11r139804 (by decide +kernel)

/-- Row (2,11), `t = 140034 + 177147z`: buyer `165190922002 + 208971104256z`. -/
def route11r140034 : Chain :=
  ⟨⟨165190922002, 208971104256⟩, 17,
    [⟨⟨58009432123, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7743324466, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨14502358027, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨30556408978, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨122225634802, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r140034_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165190922002 208971104256 :=
  path (face J) hinv route11r140034 (by decide +kernel)

/-- Row (2,11), `t = 140215 + 177147z`: buyer `165404438290 + 208971104256z`. -/
def route11r140215 : Chain :=
  ⟨⟨165404438290, 208971104256⟩, 17,
    [⟨⟨139559994802, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨103261176523, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨13083749524, 16529940864⟩, false, 7, 7⟩,
     ⟨⟨61191808363, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨103261176532, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r140215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165404438290 208971104256 :=
  path (face J) hinv route11r140215 (by decide +kernel)

/-- Row (2,11), `t = 140260 + 177147z`: buyer `165457522450 + 208971104256z`. -/
def route11r140260 : Chain :=
  ⟨⟨165457522450, 208971104256⟩, 17,
    [⟨⟨58103053138, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨7651430866, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨34431438907, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨61211446939, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r140260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165457522450 208971104256 :=
  path (face J) hinv route11r140260 (by decide +kernel)

/-- Row (2,11), `t = 140272 + 177147z`: buyer `165471678226 + 208971104256z`. -/
def route11r140272 : Chain :=
  ⟨⟨165471678226, 208971104256⟩, 17,
    [⟨⟨122433367771, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨25825788523, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r140272_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165471678226 208971104256 :=
  path (face J) hinv route11r140272 (by decide +kernel)

/-- Row (2,11), `t = 140415 + 177147z`: buyer `165640367890 + 208971104256z`. -/
def route11r140415 : Chain :=
  ⟨⟨165640367890, 208971104256⟩, 17,
    [⟨⟨87250893355, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨155112699412, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨12926058283, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨61279091083, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨130876340059, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r140415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165640367890 208971104256 :=
  path (face J) hinv route11r140415 (by decide +kernel)

/-- Row (2,11), `t = 140455 + 177147z`: buyer `165687553810 + 208971104256z`. -/
def route11r140455 : Chain :=
  ⟨⟨165687553810, 208971104256⟩, 17,
    [⟨⟨61296547627, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨30648273778, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨155156886235, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r140455_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165687553810 208971104256 :=
  path (face J) hinv route11r140455 (by decide +kernel)

/-- Row (2,11), `t = 140533 + 177147z`: buyer `165779566354 + 208971104256z`. -/
def route11r140533 : Chain :=
  ⟨⟨165779566354, 208971104256⟩, 17,
    [⟨⟨139876509106, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨21831054004, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨77621524786, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨19405381195, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨61330587931, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r140533_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165779566354 208971104256 :=
  path (face J) hinv route11r140533 (by decide +kernel)

/-- Row (2,11), `t = 140587 + 177147z`: buyer `165843267346 + 208971104256z`. -/
def route11r140587 : Chain :=
  ⟨⟨165843267346, 208971104256⟩, 17,
    [⟨⟨61354154260, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨122708308564, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r140587_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 165843267346 208971104256 :=
  path (face J) hinv route11r140587 (by decide +kernel)

/-- Row (2,11), `t = 140739 + 177147z`: buyer `166022573842 + 208971104256z`. -/
def route11r140739 : Chain :=
  ⟨⟨166022573842, 208971104256⟩, 17,
    [⟨⟨69098050324, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨15355122292, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨36893905291, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨103647075499, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨131178329947, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r140739_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166022573842 208971104256 :=
  path (face J) hinv route11r140739 (by decide +kernel)

/-- Row (2,11), `t = 141007 + 177147z`: buyer `166338719506 + 208971104256z`. -/
def route11r141007 : Chain :=
  ⟨⟨166338719506, 208971104256⟩, 17,
    [⟨⟨140348294578, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨49285546516, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨9735416596, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨61537448116, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r141007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166338719506 208971104256 :=
  path (face J) hinv route11r141007 (by decide +kernel)

/-- Row (2,11), `t = 141010 + 177147z`: buyer `166342258450 + 208971104256z`. -/
def route11r141010 : Chain :=
  ⟨⟨166342258450, 208971104256⟩, 17,
    [⟨⟨116827484635, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨7797293362, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨30769378651, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨2163471922, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨61538757355, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r141010_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166342258450 208971104256 :=
  path (face J) hinv route11r141010 (by decide +kernel)

/-- Row (2,11), `t = 141280 + 177147z`: buyer `166660763410 + 208971104256z`. -/
def route11r141280 : Chain :=
  ⟨⟨166660763410, 208971104256⟩, 17,
    [⟨⟨131682578491, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨29262795220, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨23121220987, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨61656589108, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r141280_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166660763410 208971104256 :=
  path (face J) hinv route11r141280 (by decide +kernel)

/-- Row (2,11), `t = 141307 + 177147z`: buyer `166692613906 + 208971104256z`. -/
def route11r141307 : Chain :=
  ⟨⟨166692613906, 208971104256⟩, 17,
    [⟨⟨140646892978, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨30834186139, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨19512258418, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨104065378228, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r141307_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166692613906 208971104256 :=
  path (face J) hinv route11r141307 (by decide +kernel)

/-- Row (2,11), `t = 141321 + 177147z`: buyer `166709128978 + 208971104256z`. -/
def route11r141321 : Chain :=
  ⟨⟨166709128978, 208971104256⟩, 17,
    [⟨⟨123348964123, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨7814490418, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨39028383163, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨78056766379, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r141321_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166709128978 208971104256 :=
  path (face J) hinv route11r141321 (by decide +kernel)

/-- Row (2,11), `t = 141324 + 177147z`: buyer `166712667922 + 208971104256z`. -/
def route11r141324 : Chain :=
  ⟨⟨166712667922, 208971104256⟩, 17,
    [⟨⟨15418947826, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨65861794738, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨78058423387, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r141324_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166712667922 208971104256 :=
  path (face J) hinv route11r141324 (by decide +kernel)

/-- Row (2,11), `t = 141406 + 177147z`: buyer `166809399058 + 208971104256z`. -/
def route11r141406 : Chain :=
  ⟨⟨166809399058, 208971104256⟩, 17,
    [⟨⟨140745430450, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨43933339666, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨46283682610, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨92567366578, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨123423154516, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r141406_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166809399058 208971104256 :=
  path (face J) hinv route11r141406 (by decide +kernel)

/-- Row (2,11), `t = 141553 + 177147z`: buyer `166982807314 + 208971104256z`. -/
def route11r141553 : Chain :=
  ⟨⟨166982807314, 208971104256⟩, 17,
    [⟨⟨98952774706, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨11582949394, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨61775730100, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r141553_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 166982807314 208971104256 :=
  path (face J) hinv route11r141553 (by decide +kernel)

/-- Row (2,11), `t = 141590 + 177147z`: buyer `167026454290 + 208971104256z`. -/
def route11r141590 : Chain :=
  ⟨⟨167026454290, 208971104256⟩, 17,
    [⟨⟨11585977012, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨52136896564, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨17378965522, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨123583754827, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r141590_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167026454290 208971104256 :=
  path (face J) hinv route11r141590 (by decide +kernel)

/-- Row (2,11), `t = 141632 + 177147z`: buyer `167075999506 + 208971104256z`. -/
def route11r141632 : Chain :=
  ⟨⟨167075999506, 208971104256⟩, 17,
    [⟨⟨13922999956, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨61810206859, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨30180763, 37748736⟩, false, 22, 22⟩,
     ⟨⟨34768241074, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨37127999890, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r141632_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167075999506 208971104256 :=
  path (face J) hinv route11r141632 (by decide +kernel)

/-- Row (2,11), `t = 141679 + 177147z`: buyer `167131442962 + 208971104256z`. -/
def route11r141679 : Chain :=
  ⟨⟨167131442962, 208971104256⟩, 17,
    [⟨⟨141017154994, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨123661436491, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨123661436500, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r141679_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167131442962 208971104256 :=
  path (face J) hinv route11r141679 (by decide +kernel)

/-- Row (2,11), `t = 141852 + 177147z`: buyer `167335522066 + 208971104256z`. -/
def route11r141852 : Chain :=
  ⟨⟨167335522066, 208971104256⟩, 17,
    [⟨⟨26116685650, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨61906217842, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13058342740, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨156700113940, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r141852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167335522066 208971104256 :=
  path (face J) hinv route11r141852 (by decide +kernel)

/-- Row (2,11), `t = 141901 + 177147z`: buyer `167393324818 + 208971104256z`. -/
def route11r141901 : Chain :=
  ⟨⟨167393324818, 208971104256⟩, 17,
    [⟨⟨78377121451, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨61927602130, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r141901_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167393324818 208971104256 :=
  path (face J) hinv route11r141901 (by decide +kernel)

/-- Row (2,11), `t = 142053 + 177147z`: buyer `167572631314 + 208971104256z`. -/
def route11r142053 : Chain :=
  ⟨⟨167572631314, 208971104256⟩, 17,
    [⟨⟨79531541812, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨34871589586, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨44134355602, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨61993937044, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r142053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167572631314 208971104256 :=
  path (face J) hinv route11r142053 (by decide +kernel)

/-- Row (2,11), `t = 142090 + 177147z`: buyer `167616278290 + 208971104256z`. -/
def route11r142090 : Chain :=
  ⟨⟨167616278290, 208971104256⟩, 17,
    [⟨⟨23253781627, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨132437553364, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨104642017714, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨11036462770, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨124020168715, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r142090_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167616278290 208971104256 :=
  path (face J) hinv route11r142090 (by decide +kernel)

/-- Row (2,11), `t = 142261 + 177147z`: buyer `167817998098 + 208971104256z`. -/
def route11r142261 : Chain :=
  ⟨⟨167817998098, 208971104256⟩, 17,
    [⟨⟨44198978923, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨124169422267, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r142261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 167817998098 208971104256 :=
  path (face J) hinv route11r142261 (by decide +kernel)

/-- Row (2,11), `t = 142602 + 177147z`: buyer `168220258066 + 208971104256z`. -/
def route11r142602 : Chain :=
  ⟨⟨168220258066, 208971104256⟩, 17,
    [⟨⟨141935842738, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨29536615954, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨62233528267, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨52509539476, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨132914771803, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r142602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168220258066 208971104256 :=
  path (face J) hinv route11r142602 (by decide +kernel)

/-- Row (2,11), `t = 142642 + 177147z`: buyer `168267443986 + 208971104256z`. -/
def route11r142642 : Chain :=
  ⟨⟨168267443986, 208971104256⟩, 17,
    [⟨⟨62250984811, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨35016178987, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨33238013716, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨17508089467, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨157572805339, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r142642_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168267443986 208971104256 :=
  path (face J) hinv route11r142642 (by decide +kernel)

/-- Row (2,11), `t = 142648 + 177147z`: buyer `168274521874 + 208971104256z`. -/
def route11r142648 : Chain :=
  ⟨⟨168274521874, 208971104256⟩, 17,
    [⟨⟨157579433371, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨62253603307, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r142648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168274521874 208971104256 :=
  path (face J) hinv route11r142648 (by decide +kernel)

/-- Row (2,11), `t = 142738 + 177147z`: buyer `168380690194 + 208971104256z`. -/
def route11r142738 : Chain :=
  ⟨⟨168380690194, 208971104256⟩, 17,
    [⟨⟨133041532987, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨29564785108, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨44347177684, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨84190345138, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨124585761115, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r142738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168380690194 208971104256 :=
  path (face J) hinv route11r142738 (by decide +kernel)

/-- Row (2,11), `t = 142792 + 177147z`: buyer `168444391186 + 208971104256z`. -/
def route11r142792 : Chain :=
  ⟨⟨168444391186, 208971104256⟩, 17,
    [⟨⟨31158223444, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨26289751060, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨13144875508, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨46737335179, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r142792_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168444391186 208971104256 :=
  path (face J) hinv route11r142792 (by decide +kernel)

/-- Row (2,11), `t = 142990 + 177147z`: buyer `168677961490 + 208971104256z`. -/
def route11r142990 : Chain :=
  ⟨⟨168677961490, 208971104256⟩, 17,
    [⟨⟨44425471339, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨62402856859, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r142990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168677961490 208971104256 :=
  path (face J) hinv route11r142990 (by decide +kernel)

/-- Row (2,11), `t = 143007 + 177147z`: buyer `168698015506 + 208971104256z`. -/
def route11r143007 : Chain :=
  ⟨⟨168698015506, 208971104256⟩, 17,
    [⟨⟨105317340571, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨59241004075, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨62410275883, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨13164667570, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨133292259163, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r143007_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168698015506 208971104256 :=
  path (face J) hinv route11r143007 (by decide +kernel)

/-- Row (2,11), `t = 143021 + 177147z`: buyer `168714530578 + 208971104256z`. -/
def route11r143021 : Chain :=
  ⟨⟨168714530578, 208971104256⟩, 17,
    [⟨⟨74984235796, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨487628011, 603979776⟩, false, 26, 26⟩,
     ⟨⟨1097163019, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨124832771380, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r143021_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168714530578 208971104256 :=
  path (face J) hinv route11r143021 (by decide +kernel)

/-- Row (2,11), `t = 143047 + 177147z`: buyer `168745201426 + 208971104256z`. -/
def route11r143047 : Chain :=
  ⟨⟨168745201426, 208971104256⟩, 17,
    [⟨⟨62427732427, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨33332385556, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨93641598676, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r143047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168745201426 208971104256 :=
  path (face J) hinv route11r143047 (by decide +kernel)

/-- Row (2,11), `t = 143057 + 177147z`: buyer `168756997906 + 208971104256z`. -/
def route11r143057 : Chain :=
  ⟨⟨168756997906, 208971104256⟩, 17,
    [⟨⟨150006220363, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨124864193179, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r143057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168756997906 208971104256 :=
  path (face J) hinv route11r143057 (by decide +kernel)

/-- Row (2,11), `t = 143169 + 177147z`: buyer `168889118482 + 208971104256z`. -/
def route11r143169 : Chain :=
  ⟨⟨168889118482, 208971104256⟩, 17,
    [⟨⟨142500193714, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨124961949883, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3905060914, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨13179580651, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨133443254107, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r143169_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168889118482 208971104256 :=
  path (face J) hinv route11r143169 (by decide +kernel)

/-- Row (2,11), `t = 143182 + 177147z`: buyer `168904453906 + 208971104256z`. -/
def route11r143182 : Chain :=
  ⟨⟨168904453906, 208971104256⟩, 17,
    [⟨⟨133455370987, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨29656749106, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨46864986283, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6255720523, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨124973296651, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r143182_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 168904453906 208971104256 :=
  path (face J) hinv route11r143182 (by decide +kernel)

/-- Row (2,11), `t = 143294 + 177147z`: buyer `169036574482 + 208971104256z`. -/
def route11r143294 : Chain :=
  ⟨⟨169036574482, 208971104256⟩, 17,
    [⟨⟨33389940628, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨6595543828, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨125071053364, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r143294_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169036574482 208971104256 :=
  path (face J) hinv route11r143294 (by decide +kernel)

/-- Row (2,11), `t = 143317 + 177147z`: buyer `169063706386 + 208971104256z`. -/
def route11r143317 : Chain :=
  ⟨⟨169063706386, 208971104256⟩, 17,
    [⟨⟨62545564180, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5565883339, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨140727519451, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r143317_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169063706386 208971104256 :=
  path (face J) hinv route11r143317 (by decide +kernel)

/-- Row (2,11), `t = 143386 + 177147z`: buyer `169145102098 + 208971104256z`. -/
def route11r143386 : Chain :=
  ⟨⟨169145102098, 208971104256⟩, 17,
    [⟨⟨133645512763, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨125151353515, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r143386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169145102098 208971104256 :=
  path (face J) hinv route11r143386 (by decide +kernel)

/-- Row (2,11), `t = 143508 + 177147z`: buyer `169289019154 + 208971104256z`. -/
def route11r143508 : Chain :=
  ⟨⟨169289019154, 208971104256⟩, 17,
    [⟨⟨125257838482, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9908090740, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨23485844683, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨79264725931, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r143508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169289019154 208971104256 :=
  path (face J) hinv route11r143508 (by decide +kernel)

/-- Row (2,11), `t = 143673 + 177147z`: buyer `169483661074 + 208971104256z`. -/
def route11r143673 : Chain :=
  ⟨⟨169483661074, 208971104256⟩, 17,
    [⟨⟨125401855051, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨23512847860, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨14879224027, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨44637672052, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r143673_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169483661074 208971104256 :=
  path (face J) hinv route11r143673 (by decide +kernel)

/-- Row (2,11), `t = 143764 + 177147z`: buyer `169591009042 + 208971104256z`. -/
def route11r143764 : Chain :=
  ⟨⟨169591009042, 208971104256⟩, 17,
    [⟨⟨14888648251, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨141166442827, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨70583221396, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨31370320603, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r143764_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169591009042 208971104256 :=
  path (face J) hinv route11r143764 (by decide +kernel)

/-- Row (2,11), `t = 143938 + 177147z`: buyer `169796267794 + 208971104256z`. -/
def route11r143938 : Chain :=
  ⟨⟨169796267794, 208971104256⟩, 17,
    [⟨⟨15704144299, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨62816577211, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨39751115275, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨159004461106, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r143938_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169796267794 208971104256 :=
  path (face J) hinv route11r143938 (by decide +kernel)

/-- Row (2,11), `t = 143971 + 177147z`: buyer `169835196178 + 208971104256z`. -/
def route11r143971 : Chain :=
  ⟨⟨169835196178, 208971104256⟩, 17,
    [⟨⟨44730257419, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨15707744722, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨47123234164, 57982058496⟩, false, 31, 31⟩], 17⟩

theorem row11r143971_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169835196178 208971104256 :=
  path (face J) hinv route11r143971 (by decide +kernel)

/-- Row (2,11), `t = 144060 + 177147z`: buyer `169940184850 + 208971104256z`. -/
def route11r144060 : Chain :=
  ⟨⟨169940184850, 208971104256⟩, 17,
    [⟨⟨19892403892, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨125739639442, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r144060_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 169940184850 208971104256 :=
  path (face J) hinv route11r144060 (by decide +kernel)

/-- Row (2,11), `t = 144511 + 177147z`: buyer `170472206098 + 208971104256z`. -/
def route11r144511 : Chain :=
  ⟨⟨170472206098, 208971104256⟩, 17,
    [⟨⟨143835923890, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨126133284763, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨17737493140, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨7990884658, 9795520512⟩, true, 11, 11⟩,
     ⟨⟨53212479499, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨70949972683, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r144511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170472206098 208971104256 :=
  path (face J) hinv route11r144511 (by decide +kernel)

/-- Row (2,11), `t = 144645 + 177147z`: buyer `170630278930 + 208971104256z`. -/
def route11r144645 : Chain :=
  ⟨⟨170630278930, 208971104256⟩, 17,
    [⟨⟨80982730036, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨63125121844, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17753940532, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨44939661940, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r144645_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170630278930 208971104256 :=
  path (face J) hinv route11r144645 (by decide +kernel)

/-- Row (2,11), `t = 144763 + 177147z`: buyer `170769477394 + 208971104256z`. -/
def route11r144763 : Chain :=
  ⟨⟨170769477394, 208971104256⟩, 17,
    [⟨⟨134928969787, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨63176618683, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r144763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170769477394 208971104256 :=
  path (face J) hinv route11r144763 (by decide +kernel)

/-- Row (2,11), `t = 144856 + 177147z`: buyer `170879184658 + 208971104256z`. -/
def route11r144856 : Chain :=
  ⟨⟨170879184658, 208971104256⟩, 17,
    [⟨⟨40004637652, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨126434410354, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r144856_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170879184658 208971104256 :=
  path (face J) hinv route11r144856 (by decide +kernel)

/-- Row (2,11), `t = 144879 + 177147z`: buyer `170906316562 + 208971104256z`. -/
def route11r144879 : Chain :=
  ⟨⟨170906316562, 208971104256⟩, 17,
    [⟨⟨120032968555, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨555708187, 679477248⟩, true, 23, 23⟩,
     ⟨⟨126454485394, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r144879_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 170906316562 208971104256 :=
  path (face J) hinv route11r144879 (by decide +kernel)

/-- Row (2,11), `t = 144996 + 177147z`: buyer `171044335378 + 208971104256z`. -/
def route11r144996 : Chain :=
  ⟨⟨171044335378, 208971104256⟩, 17,
    [⟨⟨81179245108, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨45048713842, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨7909787890, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨90097427764, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨63278303122, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r144996_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171044335378 208971104256 :=
  path (face J) hinv route11r144996 (by decide +kernel)

/-- Row (2,11), `t = 145269 + 177147z`: buyer `171366379282 + 208971104256z`. -/
def route11r145269 : Chain :=
  ⟨⟨171366379282, 208971104256⟩, 17,
    [⟨⟨50775223474, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨120356085268, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨63397444114, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r145269_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171366379282 208971104256 :=
  path (face J) hinv route11r145269 (by decide +kernel)

/-- Row (2,11), `t = 145320 + 177147z`: buyer `171426541330 + 208971104256z`. -/
def route11r145320 : Chain :=
  ⟨⟨171426541330, 208971104256⟩, 17,
    [⟨⟨71347163860, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨126839402443, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r145320_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171426541330 208971104256 :=
  path (face J) hinv route11r145320 (by decide +kernel)

/-- Row (2,11), `t = 145386 + 177147z`: buyer `171504398098 + 208971104256z`. -/
def route11r145386 : Chain :=
  ⟨⟨171504398098, 208971104256⟩, 17,
    [⟨⟨144706835890, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨126897009067, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨71379567604, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨107069351410, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r145386_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171504398098 208971104256 :=
  path (face J) hinv route11r145386 (by decide +kernel)

/-- Row (2,11), `t = 145459 + 177147z`: buyer `171590512402 + 208971104256z`. -/
def route11r145459 : Chain :=
  ⟨⟨171590512402, 208971104256⟩, 17,
    [⟨⟨126960725467, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨135577688788, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨95220544114, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨120513501163, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r145459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171590512402 208971104256 :=
  path (face J) hinv route11r145459 (by decide +kernel)

/-- Row (2,11), `t = 145479 + 177147z`: buyer `171614105362 + 208971104256z`. -/
def route11r145479 : Chain :=
  ⟨⟨171614105362, 208971104256⟩, 17,
    [⟨⟨90397553419, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨126978182002, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5022086347, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨33899082580, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨40176690418, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r145479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171614105362 208971104256 :=
  path (face J) hinv route11r145479 (by decide +kernel)

/-- Row (2,11), `t = 145516 + 177147z`: buyer `171657752338 + 208971104256z`. -/
def route11r145516 : Chain :=
  ⟨⟨171657752338, 208971104256⟩, 17,
    [⟨⟨107165089684, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨47628928756, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨63505238347, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨71443393138, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r145516_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171657752338 208971104256 :=
  path (face J) hinv route11r145516 (by decide +kernel)

/-- Row (2,11), `t = 145675 + 177147z`: buyer `171845316370 + 208971104256z`. -/
def route11r145675 : Chain :=
  ⟨⟨171845316370, 208971104256⟩, 17,
    [⟨⟨31787314066, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨3771639316, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨30173114539, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨127149256306, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r145675_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171845316370 208971104256 :=
  path (face J) hinv route11r145675 (by decide +kernel)

/-- Row (2,11), `t = 145705 + 177147z`: buyer `171880705810 + 208971104256z`. -/
def route11r145705 : Chain :=
  ⟨⟨171880705810, 208971104256⟩, 17,
    [⟨⟨145024345522, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨20119552210, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨496779067, 603979776⟩, true, 26, 26⟩,
     ⟨⟨71536189204, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨127175441140, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r145705_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171880705810 208971104256 :=
  path (face J) hinv route11r145705 (by decide +kernel)

/-- Row (2,11), `t = 145741 + 177147z`: buyer `171923173138 + 208971104256z`. -/
def route11r145741 : Chain :=
  ⟨⟨171923173138, 208971104256⟩, 17,
    [⟨⟨33960132955, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨45280177300, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨3183762475, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨6708174418, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨127206862939, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r145741_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171923173138 208971104256 :=
  path (face J) hinv route11r145741 (by decide +kernel)

/-- Row (2,11), `t = 145761 + 177147z`: buyer `171946766098 + 208971104256z`. -/
def route11r145761 : Chain :=
  ⟨⟨171946766098, 208971104256⟩, 17,
    [⟨⟨90572782123, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨31806079858, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨120763709524, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨135859173211, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r145761_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 171946766098 208971104256 :=
  path (face J) hinv route11r145761 (by decide +kernel)

/-- Row (2,11), `t = 145855 + 177147z`: buyer `172057653010 + 208971104256z`. -/
def route11r145855 : Chain :=
  ⟨⟨172057653010, 208971104256⟩, 17,
    [⟨⟨145173644722, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨80561059291, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨3356710804, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨23869943371, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨63653182651, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r145855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172057653010 208971104256 :=
  path (face J) hinv route11r145855 (by decide +kernel)

/-- Row (2,11), `t = 146014 + 177147z`: buyer `172245217042 + 208971104256z`. -/
def route11r146014 : Chain :=
  ⟨⟨172245217042, 208971104256⟩, 17,
    [⟨⟨68047493131, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨161297761492, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨127445144923, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r146014_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172245217042 208971104256 :=
  path (face J) hinv route11r146014 (by decide +kernel)

/-- Row (2,11), `t = 146077 + 177147z`: buyer `172319534866 + 208971104256z`. -/
def route11r146077 : Chain :=
  ⟨⟨172319534866, 208971104256⟩, 17,
    [⟨⟨127500133042, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨40341838987, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨143437649707, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r146077_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172319534866 208971104256 :=
  path (face J) hinv route11r146077 (by decide +kernel)

/-- Row (2,11), `t = 146139 + 177147z`: buyer `172392673042 + 208971104256z`. -/
def route11r146139 : Chain :=
  ⟨⟨172392673042, 208971104256⟩, 17,
    [⟨⟨80717922811, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨127554248395, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r146139_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172392673042 208971104256 :=
  path (face J) hinv route11r146139 (by decide +kernel)

/-- Row (2,11), `t = 146152 + 177147z`: buyer `172408008466 + 208971104256z`. -/
def route11r146152 : Chain :=
  ⟨⟨172408008466, 208971104256⟩, 17,
    [⟨⟨60543827371, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨8081625394, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨107633470834, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨127565595154, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨90815741083, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r146152_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172408008466 208971104256 :=
  path (face J) hinv route11r146152 (by decide +kernel)

/-- Row (2,11), `t = 146162 + 177147z`: buyer `172419804946 + 208971104256z`. -/
def route11r146162 : Chain :=
  ⟨⟨172419804946, 208971104256⟩, 17,
    [⟨⟨127574323435, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r146162_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172419804946 208971104256 :=
  path (face J) hinv route11r146162 (by decide +kernel)

/-- Row (2,11), `t = 146188 + 177147z`: buyer `172450475794 + 208971104256z`. -/
def route11r146188 : Chain :=
  ⟨⟨172450475794, 208971104256⟩, 17,
    [⟨⟨63798508459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨2990555083, 3623878656⟩, true, 27, 27⟩,
     ⟨⟨11962220338, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨121117480939, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r146188_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172450475794 208971104256 :=
  path (face J) hinv route11r146188 (by decide +kernel)

/-- Row (2,11), `t = 146221 + 177147z`: buyer `172489404178 + 208971104256z`. -/
def route11r146221 : Chain :=
  ⟨⟨172489404178, 208971104256⟩, 17,
    [⟨⟨136287924283, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨31906455067, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r146221_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172489404178 208971104256 :=
  path (face J) hinv route11r146221 (by decide +kernel)

/-- Row (2,11), `t = 146244 + 177147z`: buyer `172516536082 + 208971104256z`. -/
def route11r146244 : Chain :=
  ⟨⟨172516536082, 208971104256⟩, 17,
    [⟨⟨47867210731, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨15955736914, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r146244_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172516536082 208971104256 :=
  path (face J) hinv route11r146244 (by decide +kernel)

/-- Row (2,11), `t = 146251 + 177147z`: buyer `172524793618 + 208971104256z`. -/
def route11r146251 : Chain :=
  ⟨⟨172524793618, 208971104256⟩, 17,
    [⟨⟨22719314386, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨25559228692, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨127652005108, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r146251_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172524793618 208971104256 :=
  path (face J) hinv route11r146251 (by decide +kernel)

/-- Row (2,11), `t = 146287 + 177147z`: buyer `172567260946 + 208971104256z`. -/
def route11r146287 : Chain :=
  ⟨⟨172567260946, 208971104256⟩, 17,
    [⟨⟨53866445707, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨4488870475, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨40399834411, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨17955481906, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨127683426907, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r146287_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172567260946 208971104256 :=
  path (face J) hinv route11r146287 (by decide +kernel)

/-- Row (2,11), `t = 146341 + 177147z`: buyer `172630961938 + 208971104256z`. -/
def route11r146341 : Chain :=
  ⟨⟨172630961938, 208971104256⟩, 17,
    [⟨⟨143696879515, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨8092076338, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨53886329803, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨1995789979, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨47898959851, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r146341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172630961938 208971104256 :=
  path (face J) hinv route11r146341 (by decide +kernel)

/-- Row (2,11), `t = 146370 + 177147z`: buyer `172665171730 + 208971104256z`. -/
def route11r146370 : Chain :=
  ⟨⟨172665171730, 208971104256⟩, 17,
    [⟨⟨127755871579, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨8093679922, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨17053350283, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨60634134379, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r146370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172665171730 208971104256 :=
  path (face J) hinv route11r146370 (by decide +kernel)

/-- Row (2,11), `t = 146389 + 177147z`: buyer `172687585042 + 208971104256z`. -/
def route11r146389 : Chain :=
  ⟨⟨172687585042, 208971104256⟩, 17,
    [⟨⟨34111127899, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨143744012299, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨127772454322, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨127772455339, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r146389_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172687585042 208971104256 :=
  path (face J) hinv route11r146389 (by decide +kernel)

/-- Row (2,11), `t = 146493 + 177147z`: buyer `172810268434 + 208971104256z`. -/
def route11r146493 : Chain :=
  ⟨⟨172810268434, 208971104256⟩, 17,
    [⟨⟨107884599796, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨34135361650, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨40456724914, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨63931614715, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r146493_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172810268434 208971104256 :=
  path (face J) hinv route11r146493 (by decide +kernel)

/-- Row (2,11), `t = 146560 + 177147z`: buyer `172889304850 + 208971104256z`. -/
def route11r146560 : Chain :=
  ⟨⟨172889304850, 208971104256⟩, 17,
    [⟨⟨127921708891, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r146560_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172889304850 208971104256 :=
  path (face J) hinv route11r146560 (by decide +kernel)

/-- Row (2,11), `t = 146648 + 177147z`: buyer `172993113874 + 208971104256z`. -/
def route11r146648 : Chain :=
  ⟨⟨172993113874, 208971104256⟩, 17,
    [⟨⟨76885828372, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨3374960914, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨127998517195, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨63999258868, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r146648_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 172993113874 208971104256 :=
  path (face J) hinv route11r146648 (by decide +kernel)

/-- Row (2,11), `t = 146743 + 177147z`: buyer `173105180434 + 208971104256z`. -/
def route11r146743 : Chain :=
  ⟨⟨173105180434, 208971104256⟩, 17,
    [⟨⟨68387231755, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨8114305330, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨20262883474, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨11397871963, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨64040718187, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r146743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173105180434 208971104256 :=
  path (face J) hinv route11r146743 (by decide +kernel)

/-- Row (2,11), `t = 146833 + 177147z`: buyer `173211348754 + 208971104256z`. -/
def route11r146833 : Chain :=
  ⟨⟨173211348754, 208971104256⟩, 17,
    [⟨⟨128159990875, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨40550622139, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨27033748075, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r146833_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173211348754 208971104256 :=
  path (face J) hinv route11r146833 (by decide +kernel)

/-- Row (2,11), `t = 146852 + 177147z`: buyer `173233762066 + 208971104256z`. -/
def route11r146852 : Chain :=
  ⟨⟨173233762066, 208971104256⟩, 17,
    [⟨⟨64088287282, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨68438029483, 82556485632⟩, false, 22, 22⟩,
     ⟨⟨128176574635, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨144198646804, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨36049661371, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨38496391570, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r146852_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173233762066 208971104256 :=
  path (face J) hinv route11r146852 (by decide +kernel)

/-- Row (2,11), `t = 146854 + 177147z`: buyer `173236121362 + 208971104256z`. -/
def route11r146854 : Chain :=
  ⟨⟨173236121362, 208971104256⟩, 17,
    [⟨⟨128178320203, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨128178320212, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32044580020, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨54075228859, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r146854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173236121362 208971104256 :=
  path (face J) hinv route11r146854 (by decide +kernel)

/-- Row (2,11), `t = 146859 + 177147z`: buyer `173242019602 + 208971104256z`. -/
def route11r146859 : Chain :=
  ⟨⟨173242019602, 208971104256⟩, 17,
    [⟨⟨91255055563, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨7604587963, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨32045671099, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r146859_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173242019602 208971104256 :=
  path (face J) hinv route11r146859 (by decide +kernel)

/-- Row (2,11), `t = 146921 + 177147z`: buyer `173315157778 + 208971104256z`. -/
def route11r146921 : Chain :=
  ⟨⟨173315157778, 208971104256⟩, 17,
    [⟨⟨60862387348, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨36066599947, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨64118399860, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r146921_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173315157778 208971104256 :=
  path (face J) hinv route11r146921 (by decide +kernel)

/-- Row (2,11), `t = 146950 + 177147z`: buyer `173349367570 + 208971104256z`. -/
def route11r146950 : Chain :=
  ⟨⟨173349367570, 208971104256⟩, 17,
    [⟨⟨144294875659, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨34241850379, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨64131055858, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r146950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173349367570 208971104256 :=
  path (face J) hinv route11r146950 (by decide +kernel)

/-- Row (2,11), `t = 146962 + 177147z`: buyer `173363523346 + 208971104256z`. -/
def route11r146962 : Chain :=
  ⟨⟨173363523346, 208971104256⟩, 17,
    [⟨⟨128272585618, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨5707441099, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨6764374603, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨96204439243, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r146962_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173363523346 208971104256 :=
  path (face J) hinv route11r146962 (by decide +kernel)

/-- Row (2,11), `t = 147016 + 177147z`: buyer `173427224338 + 208971104256z`. -/
def route11r147016 : Chain :=
  ⟨⟨173427224338, 208971104256⟩, 17,
    [⟨⟨144359683156, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨32079929266, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨267634603, 322486272⟩, true, 14, 14⟩,
     ⟨⟨64159859179, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r147016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173427224338 208971104256 :=
  path (face J) hinv route11r147016 (by decide +kernel)

/-- Row (2,11), `t = 147247 + 177147z`: buyer `173699723026 + 208971104256z`. -/
def route11r147247 : Chain :=
  ⟨⟨173699723026, 208971104256⟩, 17,
    [⟨⟨146559141298, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨162659822923, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨1429627339, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨128521341586, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨18073313659, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r147247_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173699723026 208971104256 :=
  path (face J) hinv route11r147247 (by decide +kernel)

/-- Row (2,11), `t = 147274 + 177147z`: buyer `173731573522 + 208971104256z`. -/
def route11r147274 : Chain :=
  ⟨⟨173731573522, 208971104256⟩, 17,
    [⟨⟨108459766027, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨40672412308, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨128544907924, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r147274_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173731573522 208971104256 :=
  path (face J) hinv route11r147274 (by decide +kernel)

/-- Row (2,11), `t = 147289 + 177147z`: buyer `173749268242 + 208971104256z`. -/
def route11r147289 : Chain :=
  ⟨⟨173749268242, 208971104256⟩, 17,
    [⟨⟨54235406395, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨64279000171, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r147289_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173749268242 208971104256 :=
  path (face J) hinv route11r147289 (by decide +kernel)

/-- Row (2,11), `t = 147312 + 177147z`: buyer `173776400146 + 208971104256z`. -/
def route11r147312 : Chain :=
  ⟨⟨173776400146, 208971104256⟩, 17,
    [⟨⟨91536539995, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨48216778228, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨64289037691, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r147312_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173776400146 208971104256 :=
  path (face J) hinv route11r147312 (by decide +kernel)

/-- Row (2,11), `t = 147313 + 177147z`: buyer `173777579794 + 208971104256z`. -/
def route11r147313 : Chain :=
  ⟨⟨173777579794, 208971104256⟩, 17,
    [⟨⟨32144737042, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨536350555, 644972544⟩, true, 15, 15⟩,
     ⟨⟨9040707307, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨423783154, 509607936⟩, false, 21, 21⟩,
     ⟨⟨32144737051, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r147313_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173777579794 208971104256 :=
  path (face J) hinv route11r147313 (by decide +kernel)

/-- Row (2,11), `t = 147351 + 177147z`: buyer `173822406418 + 208971104256z`. -/
def route11r147351 : Chain :=
  ⟨⟨173822406418, 208971104256⟩, 17,
    [⟨⟨40693677211, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨128612115604, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨8038257202, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨144688630123, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r147351_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173822406418 208971104256 :=
  path (face J) hinv route11r147351 (by decide +kernel)

/-- Row (2,11), `t = 147458 + 177147z`: buyer `173948628754 + 208971104256z`. -/
def route11r147458 : Chain :=
  ⟨⟨173948628754, 208971104256⟩, 17,
    [⟨⟨154621003339, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨128705508235, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r147458_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173948628754 208971104256 :=
  path (face J) hinv route11r147458 (by decide +kernel)

/-- Row (2,11), `t = 147481 + 177147z`: buyer `173975760658 + 208971104256z`. -/
def route11r147481 : Chain :=
  ⟨⟨173975760658, 208971104256⟩, 17,
    [⟨⟨146792048050, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨45820776466, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨8045348914, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨128725583275, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r147481_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 173975760658 208971104256 :=
  path (face J) hinv route11r147481 (by decide +kernel)

/-- Row (2,11), `t = 147593 + 177147z`: buyer `174107881234 + 208971104256z`. -/
def route11r147593 : Chain :=
  ⟨⟨174107881234, 208971104256⟩, 17,
    [⟨⟨77381280532, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨2418165019, 2902376448⟩, true, 14, 14⟩,
     ⟨⟨128823339988, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r147593_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174107881234 208971104256 :=
  path (face J) hinv route11r147593 (by decide +kernel)

/-- Row (2,11), `t = 147666 + 177147z`: buyer `174193995538 + 208971104256z`. -/
def route11r147666 : Chain :=
  ⟨⟨174193995538, 208971104256⟩, 17,
    [⟨⟨91756507915, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨32221764091, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34408690516, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨40780670194, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r147666_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174193995538 208971104256 :=
  path (face J) hinv route11r147666 (by decide +kernel)

/-- Row (2,11), `t = 147678 + 177147z`: buyer `174208151314 + 208971104256z`. -/
def route11r147678 : Chain :=
  ⟨⟨174208151314, 208971104256⟩, 17,
    [⟨⟨145009721611, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨34411486996, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨32224382587, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r147678_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174208151314 208971104256 :=
  path (face J) hinv route11r147678 (by decide +kernel)

/-- Row (2,11), `t = 147754 + 177147z`: buyer `174297804562 + 208971104256z`. -/
def route11r147754 : Chain :=
  ⟨⟨174297804562, 208971104256⟩, 17,
    [⟨⟨34429195963, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨128963865259, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r147754_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174297804562 208971104256 :=
  path (face J) hinv route11r147754 (by decide +kernel)

/-- Row (2,11), `t = 147853 + 177147z`: buyer `174414589714 + 208971104256z`. -/
def route11r147853 : Chain :=
  ⟨⟨174414589714, 208971104256⟩, 17,
    [⟨⟨32262568795, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨11484088210, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨51678396946, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨91872705691, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r147853_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174414589714 208971104256 :=
  path (face J) hinv route11r147853 (by decide +kernel)

/-- Row (2,11), `t = 147867 + 177147z`: buyer `174431104786 + 208971104256z`. -/
def route11r147867 : Chain :=
  ⟨⟨174431104786, 208971104256⟩, 17,
    [⟨⟨54448239979, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨3230205643, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨64531247410, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨20418089995, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨137822107483, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r147867_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174431104786 208971104256 :=
  path (face J) hinv route11r147867 (by decide +kernel)

/-- Row (2,11), `t = 147922 + 177147z`: buyer `174495985426 + 208971104256z`. -/
def route11r147922 : Chain :=
  ⟨⟨174495985426, 208971104256⟩, 17,
    [⟨⟨137873371195, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨129110500315, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨3404280763, 4076863488⟩, false, 24, 24⟩,
     ⟨⟨11489447602, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨24208218811, 28991029248⟩, false, 30, 30⟩], 17⟩

theorem row11r147922_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174495985426 208971104256 :=
  path (face J) hinv route11r147922 (by decide +kernel)

/-- Row (2,11), `t = 147959 + 177147z`: buyer `174539632402 + 208971104256z`. -/
def route11r147959 : Chain :=
  ⟨⟨174539632402, 208971104256⟩, 17,
    [⟨⟨14544969364, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨129142795051, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨155146340116, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨32285698507, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨38786584978, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r147959_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174539632402 208971104256 :=
  path (face J) hinv route11r147959 (by decide +kernel)

/-- Row (2,11), `t = 147967 + 177147z`: buyer `174549069586 + 208971104256z`. -/
def route11r147967 : Chain :=
  ⟨⟨174549069586, 208971104256⟩, 17,
    [⟨⟨147275777458, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨45971771410, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨96862333330, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨64574888788, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r147967_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174549069586 208971104256 :=
  path (face J) hinv route11r147967 (by decide +kernel)

/-- Row (2,11), `t = 147988 + 177147z`: buyer `174573842194 + 208971104256z`. -/
def route11r147988 : Chain :=
  ⟨⟨174573842194, 208971104256⟩, 17,
    [⟨⟨122608789003, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨64584053524, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32292026740, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r147988_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174573842194 208971104256 :=
  path (face J) hinv route11r147988 (by decide +kernel)

/-- Row (2,11), `t = 148004 + 177147z`: buyer `174592716562 + 208971104256z`. -/
def route11r148004 : Chain :=
  ⟨⟨174592716562, 208971104256⟩, 17,
    [⟨⟨96886554130, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨64591036084, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨10218503755, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨9083114443, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨1077732811, 1289945088⟩, true, 16, 16⟩,
     ⟨⟨38798381458, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r148004_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174592716562 208971104256 :=
  path (face J) hinv route11r148004 (by decide +kernel)

/-- Row (2,11), `t = 148042 + 177147z`: buyer `174637543186 + 208971104256z`. -/
def route11r148042 : Chain :=
  ⟨⟨174637543186, 208971104256⟩, 17,
    [⟨⟨147350427058, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨81769018843, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨16151904955, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨51744457234, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨64607619826, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r148042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174637543186 208971104256 :=
  path (face J) hinv route11r148042 (by decide +kernel)

/-- Row (2,11), `t = 148047 + 177147z`: buyer `174643441426 + 208971104256z`. -/
def route11r148047 : Chain :=
  ⟨⟨174643441426, 208971104256⟩, 17,
    [⟨⟨129219603796, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨16152450580, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨15332208859, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨45996626548, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r148047_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174643441426 208971104256 :=
  path (face J) hinv route11r148047 (by decide +kernel)

/-- Row (2,11), `t = 148138 + 177147z`: buyer `174750789394 + 208971104256z`. -/
def route11r148138 : Chain :=
  ⟨⟨174750789394, 208971104256⟩, 17,
    [⟨⟨15341633083, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨96974273323, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨32324757778, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r148138_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174750789394 208971104256 :=
  path (face J) hinv route11r148138 (by decide +kernel)

/-- Row (2,11), `t = 148240 + 177147z`: buyer `174871113490 + 208971104256z`. -/
def route11r148240 : Chain :=
  ⟨⟨174871113490, 208971104256⟩, 17,
    [⟨⟨54585587611, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨48520522324, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨64694029780, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r148240_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174871113490 208971104256 :=
  path (face J) hinv route11r148240 (by decide +kernel)

/-- Row (2,11), `t = 148261 + 177147z`: buyer `174895886098 + 208971104256z`. -/
def route11r148261 : Chain :=
  ⟨⟨174895886098, 208971104256⟩, 17,
    [⟨⟨147568403890, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨92126228059, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨49189467979, 58773123072⟩, false, 12, 12⟩,
     ⟨⟨48527395867, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨64703194516, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨32351597236, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r148261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174895886098 208971104256 :=
  path (face J) hinv route11r148261 (by decide +kernel)

/-- Row (2,11), `t = 148300 + 177147z`: buyer `174941892370 + 208971104256z`. -/
def route11r148300 : Chain :=
  ⟨⟨174941892370, 208971104256⟩, 17,
    [⟨⟨138225692692, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨5119470100, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨129440429227, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r148300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 174941892370 208971104256 :=
  path (face J) hinv route11r148300 (by decide +kernel)

/-- Row (2,11), `t = 148366 + 177147z`: buyer `175019749138 + 208971104256z`. -/
def route11r148366 : Chain :=
  ⟨⟨175019749138, 208971104256⟩, 17,
    [⟨⟨40973987899, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨109263967732, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨64749017908, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨129498035860, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r148366_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175019749138 208971104256 :=
  path (face J) hinv route11r148366 (by decide +kernel)

/-- Row (2,11), `t = 148573 + 177147z`: buyer `175263936274 + 208971104256z`. -/
def route11r148573 : Chain :=
  ⟨⟨175263936274, 208971104256⟩, 17,
    [⟨⟨129678711211, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r148573_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175263936274 208971104256 :=
  path (face J) hinv route11r148573 (by decide +kernel)

/-- Row (2,11), `t = 148662 + 177147z`: buyer `175368924946 + 208971104256z`. -/
def route11r148662 : Chain :=
  ⟨⟨175368924946, 208971104256⟩, 17,
    [⟨⟨61583600530, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨24329323666, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨129756392884, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r148662_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175368924946 208971104256 :=
  path (face J) hinv route11r148662 (by decide +kernel)

/-- Row (2,11), `t = 148698 + 177147z`: buyer `175411392274 + 208971104256z`. -/
def route11r148698 : Chain :=
  ⟨⟨175411392274, 208971104256⟩, 17,
    [⟨⟨148003362226, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨46198885204, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨20532837844, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨129787814683, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r148698_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175411392274 208971104256 :=
  path (face J) hinv route11r148698 (by decide +kernel)

/-- Row (2,11), `t = 148786 + 177147z`: buyer `175515201298 + 208971104256z`. -/
def route11r148786 : Chain :=
  ⟨⟨175515201298, 208971104256⟩, 17,
    [⟨⟨138678677524, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨109573276123, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨129864623572, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨64932311764, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r148786_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175515201298 208971104256 :=
  path (face J) hinv route11r148786 (by decide +kernel)

/-- Row (2,11), `t = 148935 + 177147z`: buyer `175690968850 + 208971104256z`. -/
def route11r148935 : Chain :=
  ⟨⟨175690968850, 208971104256⟩, 17,
    [⟨⟨61696691380, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨129994675732, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨129994674868, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r148935_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175690968850 208971104256 :=
  path (face J) hinv route11r148935 (by decide +kernel)

/-- Row (2,11), `t = 149059 + 177147z`: buyer `175837245202 + 208971104256z`. -/
def route11r149059 : Chain :=
  ⟨⟨175837245202, 208971104256⟩, 17,
    [⟨⟨104199849010, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨482406706, 573308928⟩, true, 18, 18⟩,
     ⟨⟨18295721524, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨65051452756, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r149059_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175837245202 208971104256 :=
  path (face J) hinv route11r149059 (by decide +kernel)

/-- Row (2,11), `t = 149068 + 177147z`: buyer `175847862034 + 208971104256z`. -/
def route11r149068 : Chain :=
  ⟨⟨175847862034, 208971104256⟩, 17,
    [⟨⟨61751786923, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨32527690228, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨48791535355, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨92627680411, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r149068_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175847862034 208971104256 :=
  path (face J) hinv route11r149068 (by decide +kernel)

/-- Row (2,11), `t = 149119 + 177147z`: buyer `175908024082 + 208971104256z`. -/
def route11r149119 : Chain :=
  ⟨⟨175908024082, 208971104256⟩, 17,
    [⟨⟨148422395314, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨73212342283, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨32538818548, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨130155275179, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r149119_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 175908024082 208971104256 :=
  path (face J) hinv route11r149119 (by decide +kernel)

/-- Row (2,11), `t = 149218 + 177147z`: buyer `176024809234 + 208971104256z`. -/
def route11r149218 : Chain :=
  ⟨⟨176024809234, 208971104256⟩, 17,
    [⟨⟨32560421275, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨34770332683, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨24420315979, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨61813924786, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨18315236971, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r149218_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176024809234 208971104256 :=
  path (face J) hinv route11r149218 (by decide +kernel)

/-- Row (2,11), `t = 149300 + 177147z`: buyer `176121540370 + 208971104256z`. -/
def route11r149300 : Chain :=
  ⟨⟨176121540370, 208971104256⟩, 17,
    [⟨⟨130313257003, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨39138120082, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r149300_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176121540370 208971104256 :=
  path (face J) hinv route11r149300 (by decide +kernel)

/-- Row (2,11), `t = 149353 + 177147z`: buyer `176184061714 + 208971104256z`. -/
def route11r149353 : Chain :=
  ⟨⟨176184061714, 208971104256⟩, 17,
    [⟨⟨146654456491, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨30934924210, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨5800298347, 6879707136⟩, false, 20, 20⟩,
     ⟨⟨32589879220, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r149353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176184061714 208971104256 :=
  path (face J) hinv route11r149353 (by decide +kernel)

/-- Row (2,11), `t = 149416 + 177147z`: buyer `176258379538 + 208971104256z`. -/
def route11r149416 : Chain :=
  ⟨⟨176258379538, 208971104256⟩, 17,
    [⟨⟨69632940043, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨46421960050, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨16301813140, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨1146221236, 1358954496⟩, false, 24, 24⟩,
     ⟨⟨97810878772, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r149416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176258379538 208971104256 :=
  path (face J) hinv route11r149416 (by decide +kernel)

/-- Row (2,11), `t = 149540 + 177147z`: buyer `176404655890 + 208971104256z`. -/
def route11r149540 : Chain :=
  ⟨⟨176404655890, 208971104256⟩, 17,
    [⟨⟨14700387988, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨110128558267, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨88202327986, 104485552128⟩, true, 16, 16⟩,
     ⟨⟨130522735675, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨61947314002, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r149540_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176404655890 208971104256 :=
  path (face J) hinv route11r149540 (by decide +kernel)

/-- Row (2,11), `t = 149646 + 177147z`: buyer `176529698578 + 208971104256z`. -/
def route11r149646 : Chain :=
  ⟨⟨176529698578, 208971104256⟩, 17,
    [⟨⟨130615255387, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨9183885067, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨51079195, 60466176⟩, false, 10, 10⟩,
     ⟨⟨34870063915, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨97961441563, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r149646_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176529698578 208971104256 :=
  path (face J) hinv route11r149646 (by decide +kernel)

/-- Row (2,11), `t = 149677 + 177147z`: buyer `176566267666 + 208971104256z`. -/
def route11r149677 : Chain :=
  ⟨⟨176566267666, 208971104256⟩, 17,
    [⟨⟨46503049906, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨24495433714, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨48990867220, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨65321156539, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r149677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176566267666 208971104256 :=
  path (face J) hinv route11r149677 (by decide +kernel)

/-- Row (2,11), `t = 149710 + 177147z`: buyer `176605196050 + 208971104256z`. -/
def route11r149710 : Chain :=
  ⟨⟨176605196050, 208971104256⟩, 17,
    [⟨⟨34884976987, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨16333889554, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨73502502859, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨31008868363, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨110253754459, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r149710_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176605196050 208971104256 :=
  path (face J) hinv route11r149710 (by decide +kernel)

/-- Row (2,11), `t = 149731 + 177147z`: buyer `176629968658 + 208971104256z`. -/
def route11r149731 : Chain :=
  ⟨⟨176629968658, 208971104256⟩, 17,
    [⟨⟨98017084306, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨12252135538, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨130689445780, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r149731_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 176629968658 208971104256 :=
  path (face J) hinv route11r149731 (by decide +kernel)

/-- Row (2,11), `t = 150277 + 177147z`: buyer `177274056466 + 208971104256z`. -/
def route11r150277 : Chain :=
  ⟨⟨177274056466, 208971104256⟩, 17,
    [⟨⟨98374507282, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨41501745298, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨18012907, 21233664⟩, false, 18, 18⟩,
     ⟨⟨131166009748, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r150277_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177274056466 208971104256 :=
  path (face J) hinv route11r150277 (by decide +kernel)

/-- Row (2,11), `t = 150325 + 177147z`: buyer `177330679570 + 208971104256z`. -/
def route11r150325 : Chain :=
  ⟨⟨177330679570, 208971104256⟩, 17,
    [⟨⟨15568125499, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨52542423595, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨32801976379, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨55353335284, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨32801976370, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r150325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177330679570 208971104256 :=
  path (face J) hinv route11r150325 (by decide +kernel)

/-- Row (2,11), `t = 150594 + 177147z`: buyer `177648004882 + 208971104256z`. -/
def route11r150594 : Chain :=
  ⟨⟨177648004882, 208971104256⟩, 17,
    [⟨⟨98582022091, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨131442696235, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨16430337019, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r150594_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177648004882 208971104256 :=
  path (face J) hinv route11r150594 (by decide +kernel)

/-- Row (2,11), `t = 150846 + 177147z`: buyer `177945276178 + 208971104256z`. -/
def route11r150846 : Chain :=
  ⟨⟨177945276178, 208971104256⟩, 17,
    [⟨⟨46866245563, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨52724526283, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨11716561396, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨131662648756, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r150846_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177945276178 208971104256 :=
  path (face J) hinv route11r150846 (by decide +kernel)

/-- Row (2,11), `t = 150864 + 177147z`: buyer `177966509842 + 208971104256z`. -/
def route11r150864 : Chain :=
  ⟨⟨177966509842, 208971104256⟩, 17,
    [⟨⟨93743675947, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨65839179826, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨16459794955, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨124991567956, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨140615513947, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r150864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 177966509842 208971104256 :=
  path (face J) hinv route11r150864 (by decide +kernel)

/-- Row (2,11), `t = 150973 + 177147z`: buyer `178095091474 + 208971104256z`. -/
def route11r150973 : Chain :=
  ⟨⟨178095091474, 208971104256⟩, 17,
    [⟨⟨140717109268, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨12353765419, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨32943374452, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨65886748939, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r150973_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178095091474 208971104256 :=
  path (face J) hinv route11r150973 (by decide +kernel)

/-- Row (2,11), `t = 151234 + 177147z`: buyer `178402979602 + 208971104256z`. -/
def route11r151234 : Chain :=
  ⟨⟨178402979602, 208971104256⟩, 17,
    [⟨⟨125298114580, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨132001305931, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r151234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178402979602 208971104256 :=
  path (face J) hinv route11r151234 (by decide +kernel)

/-- Row (2,11), `t = 151284 + 177147z`: buyer `178461962002 + 208971104256z`. -/
def route11r151284 : Chain :=
  ⟨⟨178461962002, 208971104256⟩, 17,
    [⟨⟨132044947291, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨37137641419, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨10444961611, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨66022473394, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨99033710491, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r151284_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178461962002 208971104256 :=
  path (face J) hinv route11r151284 (by decide +kernel)

/-- Row (2,11), `t = 151315 + 177147z`: buyer `178498531090 + 208971104256z`. -/
def route11r151315 : Chain :=
  ⟨⟨178498531090, 208971104256⟩, 17,
    [⟨⟨84717076276, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨125365223476, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨16509000619, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨66036002491, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r151315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178498531090 208971104256 :=
  path (face J) hinv route11r151315 (by decide +kernel)

/-- Row (2,11), `t = 151353 + 177147z`: buyer `178543357714 + 208971104256z`. -/
def route11r151353 : Chain :=
  ⟨⟨178543357714, 208971104256⟩, 17,
    [⟨⟨33026293099, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨31349176651, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨83597804434, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r151353_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178543357714 208971104256 :=
  path (face J) hinv route11r151353 (by decide +kernel)

/-- Row (2,11), `t = 151612 + 177147z`: buyer `178848886546 + 208971104256z`. -/
def route11r151612 : Chain :=
  ⟨⟨178848886546, 208971104256⟩, 17,
    [⟨⟨150903748018, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨47104233490, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨74436319540, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨12406053268, 14495514624⟩, false, 29, 29⟩,
     ⟨⟨132331234834, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r151612_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178848886546 208971104256 :=
  path (face J) hinv route11r151612 (by decide +kernel)

/-- Row (2,11), `t = 151659 + 177147z`: buyer `178904330002 + 208971104256z`. -/
def route11r151659 : Chain :=
  ⟨⟨178904330002, 208971104256⟩, 17,
    [⟨⟨132372257707, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨2944927243, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨111689092468, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r151659_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 178904330002 208971104256 :=
  path (face J) hinv route11r151659 (by decide +kernel)

/-- Row (2,11), `t = 151899 + 177147z`: buyer `179187445522 + 208971104256z`. -/
def route11r151899 : Chain :=
  ⟨⟨179187445522, 208971104256⟩, 17,
    [⟨⟨132581736379, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨37288611604, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨111865839922, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨167798760139, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r151899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179187445522 208971104256 :=
  path (face J) hinv route11r151899 (by decide +kernel)

/-- Row (2,11), `t = 152088 + 177147z`: buyer `179410398994 + 208971104256z`. -/
def route11r152088 : Chain :=
  ⟨⟨179410398994, 208971104256⟩, 17,
    [⟨⟨10500471451, 12230590464⟩, false, 24, 24⟩,
     ⟨⟨35439091156, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨132746699764, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨28001257003, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨66373350427, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r152088_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179410398994 208971104256 :=
  path (face J) hinv route11r152088 (by decide +kernel)

/-- Row (2,11), `t = 152134 + 177147z`: buyer `179464662802 + 208971104256z`. -/
def route11r152134 : Chain :=
  ⟨⟨179464662802, 208971104256⟩, 17,
    [⟨⟨28009726363, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨35449809931, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨66393425458, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15755471083, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨66393425467, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r152134_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179464662802 208971104256 :=
  path (face J) hinv route11r152134 (by decide +kernel)

/-- Row (2,11), `t = 152165 + 177147z`: buyer `179501231890 + 208971104256z`. -/
def route11r152165 : Chain :=
  ⟨⟨179501231890, 208971104256⟩, 17,
    [⟨⟨63034726132, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨18676955899, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨74707823602, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨132813908596, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r152165_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179501231890 208971104256 :=
  path (face J) hinv route11r152165 (by decide +kernel)

/-- Row (2,11), `t = 152227 + 177147z`: buyer `179574370066 + 208971104256z`. -/
def route11r152227 : Chain :=
  ⟨⟨179574370066, 208971104256⟩, 17,
    [⟨⟨99651017908, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨132868024084, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨82109908, 95551488⟩, false, 17, 17⟩,
     ⟨⟨33217005979, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r152227_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179574370066 208971104256 :=
  path (face J) hinv route11r152227 (by decide +kernel)

/-- Row (2,11), `t = 152421 + 177147z`: buyer `179803221778 + 208971104256z`. -/
def route11r152421 : Chain :=
  ⟨⟨179803221778, 208971104256⟩, 17,
    [⟨⟨66518676235, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨15785193691, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨47355581044, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r152421_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179803221778 208971104256 :=
  path (face J) hinv route11r152421 (by decide +kernel)

/-- Row (2,11), `t = 152502 + 177147z`: buyer `179898773266 + 208971104256z`. -/
def route11r152502 : Chain :=
  ⟨⟨179898773266, 208971104256⟩, 17,
    [⟨⟨99831038644, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨66554025778, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r152502_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 179898773266 208971104256 :=
  path (face J) hinv route11r152502 (by decide +kernel)

/-- Row (2,11), `t = 152611 + 177147z`: buyer `180027354898 + 208971104256z`. -/
def route11r152611 : Chain :=
  ⟨⟨180027354898, 208971104256⟩, 17,
    [⟨⟨94829223979, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨99902391508, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨74926794475, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨66601594891, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r152611_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180027354898 208971104256 :=
  path (face J) hinv route11r152611 (by decide +kernel)

/-- Row (2,11), `t = 152680 + 177147z`: buyer `180108750610 + 208971104256z`. -/
def route11r152680 : Chain :=
  ⟨⟨180108750610, 208971104256⟩, 17,
    [⟨⟨126496132084, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨16657926859, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨66631707451, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r152680_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180108750610 208971104256 :=
  path (face J) hinv route11r152680 (by decide +kernel)

/-- Row (2,11), `t = 152688 + 177147z`: buyer `180118187794 + 208971104256z`. -/
def route11r152688 : Chain :=
  ⟨⟨180118187794, 208971104256⟩, 17,
    [⟨⟨56223448939, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨31625690059, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨133270397524, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r152688_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180118187794 208971104256 :=
  path (face J) hinv route11r152688 (by decide +kernel)

/-- Row (2,11), `t = 152727 + 177147z`: buyer `180164194066 + 208971104256z`. -/
def route11r152727 : Chain :=
  ⟨⟨180164194066, 208971104256⟩, 17,
    [⟨⟨84356714548, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨33326109451, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨28118904850, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r152727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180164194066 208971104256 :=
  path (face J) hinv route11r152727 (by decide +kernel)

/-- Row (2,11), `t = 152773 + 177147z`: buyer `180218457874 + 208971104256z`. -/
def route11r152773 : Chain :=
  ⟨⟨180218457874, 208971104256⟩, 17,
    [⟨⟨85533369652, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨126573183028, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨133344586900, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨33336146971, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r152773_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180218457874 208971104256 :=
  path (face J) hinv route11r152773 (by decide +kernel)

/-- Row (2,11), `t = 152835 + 177147z`: buyer `180291596050 + 208971104256z`. -/
def route11r152835 : Chain :=
  ⟨⟨180291596050, 208971104256⟩, 17,
    [⟨⟨8903288692, 10319560704⟩, true, 19, 19⟩,
     ⟨⟨35613154891, 41278242816⟩, false, 21, 21⟩,
     ⟨⟨9379596340, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨66699351604, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r152835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180291596050 208971104256 :=
  path (face J) hinv route11r152835 (by decide +kernel)

/-- Row (2,11), `t = 152854 + 177147z`: buyer `180314009362 + 208971104256z`. -/
def route11r152854 : Chain :=
  ⟨⟨180314009362, 208971104256⟩, 17,
    [⟨⟨94980218923, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨260576731, 301989888⟩, true, 25, 25⟩,
     ⟨⟨195432562, 226492416⟩, false, 23, 23⟩,
     ⟨⟨3126920788, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨75046098898, 86973087744⟩, true, 30, 30⟩], 17⟩

theorem row11r152854_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180314009362 208971104256 :=
  path (face J) hinv route11r152854 (by decide +kernel)

/-- Row (2,11), `t = 152872 + 177147z`: buyer `180335243026 + 208971104256z`. -/
def route11r152872 : Chain :=
  ⟨⟨180335243026, 208971104256⟩, 17,
    [⟨⟨152157861298, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨37527468139, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨150109872562, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨133430997835, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r152872_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180335243026 208971104256 :=
  path (face J) hinv route11r152872 (by decide +kernel)

/-- Row (2,11), `t = 152961 + 177147z`: buyer `180440231698 + 208971104256z`. -/
def route11r152961 : Chain :=
  ⟨⟨180440231698, 208971104256⟩, 17,
    [⟨⟨152246445490, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨133508679499, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨133508679508, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r152961_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180440231698 208971104256 :=
  path (face J) hinv route11r152961 (by decide +kernel)

/-- Row (2,11), `t = 153234 + 177147z`: buyer `180762275602 + 208971104256z`. -/
def route11r153234 : Chain :=
  ⟨⟨180762275602, 208971104256⟩, 17,
    [⟨⟨152518170034, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨133746961483, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨100310221234, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨156911698, 181398528⟩, true, 10, 10⟩,
     ⟨⟨133746961492, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r153234_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180762275602 208971104256 :=
  path (face J) hinv route11r153234 (by decide +kernel)

/-- Row (2,11), `t = 153349 + 177147z`: buyer `180897935122 + 208971104256z`. -/
def route11r153349 : Chain :=
  ⟨⟨180897935122, 208971104256⟩, 17,
    [⟨⟨152632632754, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨127050401611, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨50192751250, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨133847336683, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r153349_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 180897935122 208971104256 :=
  path (face J) hinv route11r153349 (by decide +kernel)

/-- Row (2,11), `t = 153520 + 177147z`: buyer `181099654930 + 208971104256z`. -/
def route11r153520 : Chain :=
  ⟨⟨181099654930, 208971104256⟩, 17,
    [⟨⟨50248721323, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨100497442708, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨75373082002, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨133996590235, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r153520_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181099654930 208971104256 :=
  path (face J) hinv route11r153520 (by decide +kernel)

/-- Row (2,11), `t = 153537 + 177147z`: buyer `181119708946 + 208971104256z`. -/
def route11r153537 : Chain :=
  ⟨⟨181119708946, 208971104256⟩, 17,
    [⟨⟨95404620331, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨2981394388, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨25127142859, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨33502857076, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨143106930523, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r153537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181119708946 208971104256 :=
  path (face J) hinv route11r153537 (by decide +kernel)

/-- Row (2,11), `t = 153636 + 177147z`: buyer `181236494098 + 208971104256z`. -/
def route11r153636 : Chain :=
  ⟨⟨181236494098, 208971104256⟩, 17,
    [⟨⟨134097838228, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1988877844, 2293235712⟩, false, 20, 20⟩,
     ⟨⟨71599602610, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨47733068404, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r153636_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181236494098 208971104256 :=
  path (face J) hinv route11r153636 (by decide +kernel)

/-- Row (2,11), `t = 153727 + 177147z`: buyer `181343842066 + 208971104256z`. -/
def route11r153727 : Chain :=
  ⟨⟨181343842066, 208971104256⟩, 17,
    [⟨⟨56606033908, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨31840893874, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨1768938418, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨2591218, 2985984⟩, true, 12, 12⟩,
     ⟨⟨134177265586, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r153727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181343842066 208971104256 :=
  path (face J) hinv route11r153727 (by decide +kernel)

/-- Row (2,11), `t = 154066 + 177147z`: buyer `181743742738 + 208971104256z`. -/
def route11r154066 : Chain :=
  ⟨⟨181743742738, 208971104256⟩, 17,
    [⟨⟨50427432811, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨134473154203, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r154066_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 181743742738 208971104256 :=
  path (face J) hinv route11r154066 (by decide +kernel)

/-- Row (2,11), `t = 154339 + 177147z`: buyer `182065786642 + 208971104256z`. -/
def route11r154339 : Chain :=
  ⟨⟨182065786642, 208971104256⟩, 17,
    [⟨⟨153618007474, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨134711436178, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨134711436187, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r154339_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182065786642 208971104256 :=
  path (face J) hinv route11r154339 (by decide +kernel)

/-- Row (2,11), `t = 154441 + 177147z`: buyer `182186110738 + 208971104256z`. -/
def route11r154441 : Chain :=
  ⟨⟨182186110738, 208971104256⟩, 17,
    [⟨⟨151650522667, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨134800464619, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r154441_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182186110738 208971104256 :=
  path (face J) hinv route11r154441 (by decide +kernel)

/-- Row (2,11), `t = 154546 + 177147z`: buyer `182309973778 + 208971104256z`. -/
def route11r154546 : Chain :=
  ⟨⟨182309973778, 208971104256⟩, 17,
    [⟨⟨18969203179, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨75876812722, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨134892111538, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r154546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182309973778 208971104256 :=
  path (face J) hinv route11r154546 (by decide +kernel)

/-- Row (2,11), `t = 154657 + 177147z`: buyer `182440914706 + 208971104256z`. -/
def route11r154657 : Chain :=
  ⟨⟨182440914706, 208971104256⟩, 17,
    [⟨⟨8436812212, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1581902290, 1811939328⟩, false, 26, 26⟩,
     ⟨⟨12012570514, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨54056567314, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨96100564123, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r154657_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182440914706 208971104256 :=
  path (face J) hinv route11r154657 (by decide +kernel)

/-- Row (2,11), `t = 154726 + 177147z`: buyer `182522310418 + 208971104256z`. -/
def route11r154726 : Chain :=
  ⟨⟨182522310418, 208971104256⟩, 17,
    [⟨⟨144215158843, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨28486944955, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨33762304882, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨56973890098, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨67524610267, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r154726_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182522310418 208971104256 :=
  path (face J) hinv route11r154726 (by decide +kernel)

/-- Row (2,11), `t = 154746 + 177147z`: buyer `182545903378 + 208971104256z`. -/
def route11r154746 : Chain :=
  ⟨⟨182545903378, 208971104256⟩, 17,
    [⟨⟨54087675058, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨28490627188, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨96155866900, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨67533338548, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r154746_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182545903378 208971104256 :=
  path (face J) hinv route11r154746 (by decide +kernel)

/-- Row (2,11), `t = 154749 + 177147z`: buyer `182549442322 + 208971104256z`. -/
def route11r154749 : Chain :=
  ⟨⟨182549442322, 208971104256⟩, 17,
    [⟨⟨67534647787, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r154749_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182549442322 208971104256 :=
  path (face J) hinv route11r154749 (by decide +kernel)

/-- Row (2,11), `t = 154849 + 177147z`: buyer `182667407122 + 208971104256z`. -/
def route11r154849 : Chain :=
  ⟨⟨182667407122, 208971104256⟩, 17,
    [⟨⟨154125624754, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨32073289588, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨48109934539, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨135156578356, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r154849_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182667407122 208971104256 :=
  path (face J) hinv route11r154849 (by decide +kernel)

/-- Row (2,11), `t = 154974 + 177147z`: buyer `182814863122 + 208971104256z`. -/
def route11r154974 : Chain :=
  ⟨⟨182814863122, 208971104256⟩, 17,
    [⟨⟨28532604754, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨16908210226, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨16908210235, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨9510868180, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨171195628564, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r154974_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182814863122 208971104256 :=
  path (face J) hinv route11r154974 (by decide +kernel)

/-- Row (2,11), `t = 155094 + 177147z`: buyer `182956420882 + 208971104256z`. -/
def route11r155094 : Chain :=
  ⟨⟨182956420882, 208971104256⟩, 17,
    [⟨⟨86832832564, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨67685210578, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨48186053236, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r155094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 182956420882 208971104256 :=
  path (face J) hinv route11r155094 (by decide +kernel)

/-- Row (2,11), `t = 155148 + 177147z`: buyer `183020121874 + 208971104256z`. -/
def route11r155148 : Chain :=
  ⟨⟨183020121874, 208971104256⟩, 17,
    [⟨⟨67708776916, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨101563165396, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r155148_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183020121874 208971104256 :=
  path (face J) hinv route11r155148 (by decide +kernel)

/-- Row (2,11), `t = 155283 + 177147z`: buyer `183179374354 + 208971104256z`. -/
def route11r155283 : Chain :=
  ⟨⟨183179374354, 208971104256⟩, 17,
    [⟨⟨108550740331, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨101651539186, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨3015298324, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨135535385611, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r155283_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183179374354 208971104256 :=
  path (face J) hinv route11r155283 (by decide +kernel)

/-- Row (2,11), `t = 155395 + 177147z`: buyer `183311494930 + 208971104256z`. -/
def route11r155395 : Chain :=
  ⟨⟨183311494930, 208971104256⟩, 17,
    [⟨⟨154669073842, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨135633142315, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨67816570996, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨25431214132, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨135633142324, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r155395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183311494930 208971104256 :=
  path (face J) hinv route11r155395 (by decide +kernel)

/-- Row (2,11), `t = 155431 + 177147z`: buyer `183353962258 + 208971104256z`. -/
def route11r155431 : Chain :=
  ⟨⟨183353962258, 208971104256⟩, 17,
    [⟨⟨135664564123, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r155431_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183353962258 208971104256 :=
  path (face J) hinv route11r155431 (by decide +kernel)

/-- Row (2,11), `t = 155562 + 177147z`: buyer `183508496146 + 208971104256z`. -/
def route11r155562 : Chain :=
  ⟨⟨183508496146, 208971104256⟩, 17,
    [⟨⟨154835293618, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨67889452276, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨101834178418, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨144994367323, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r155562_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183508496146 208971104256 :=
  path (face J) hinv route11r155562 (by decide +kernel)

/-- Row (2,11), `t = 155694 + 177147z`: buyer `183664209682 + 208971104256z`. -/
def route11r155694 : Chain :=
  ⟨⟨183664209682, 208971104256⟩, 17,
    [⟨⟨67947058900, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨101920588372, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r155694_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183664209682 208971104256 :=
  path (face J) hinv route11r155694 (by decide +kernel)

/-- Row (2,11), `t = 155704 + 177147z`: buyer `183676006162 + 208971104256z`. -/
def route11r155704 : Chain :=
  ⟨⟨183676006162, 208971104256⟩, 17,
    [⟨⟨135902846107, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r155704_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183676006162 208971104256 :=
  path (face J) hinv route11r155704 (by decide +kernel)

/-- Row (2,11), `t = 155715 + 177147z`: buyer `183688982290 + 208971104256z`. -/
def route11r155715 : Chain :=
  ⟨⟨183688982290, 208971104256⟩, 17,
    [⟨⟨33978111796, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨57338063668, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r155715_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183688982290 208971104256 :=
  path (face J) hinv route11r155715 (by decide +kernel)

/-- Row (2,11), `t = 155727 + 177147z`: buyer `183703138066 + 208971104256z`. -/
def route11r155727 : Chain :=
  ⟨⟨183703138066, 208971104256⟩, 17,
    [⟨⟨135922921147, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨86013723538, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r155727_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183703138066 208971104256 :=
  path (face J) hinv route11r155727 (by decide +kernel)

/-- Row (2,11), `t = 155806 + 177147z`: buyer `183796330258 + 208971104256z`. -/
def route11r155806 : Chain :=
  ⟨⟨183796330258, 208971104256⟩, 17,
    [⟨⟨152990858827, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨50996952946, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨16135754644, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨135991874539, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r155806_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183796330258 208971104256 :=
  path (face J) hinv route11r155806 (by decide +kernel)

/-- Row (2,11), `t = 155931 + 177147z`: buyer `183943786258 + 208971104256z`. -/
def route11r155931 : Chain :=
  ⟨⟨183943786258, 208971104256⟩, 17,
    [⟨⟨87301445428, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨48446100082, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨136100978011, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r155931_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183943786258 208971104256 :=
  path (face J) hinv route11r155931 (by decide +kernel)

/-- Row (2,11), `t = 155977 + 177147z`: buyer `183998050066 + 208971104256z`. -/
def route11r155977 : Chain :=
  ⟨⟨183998050066, 208971104256⟩, 17,
    [⟨⟨136141128091, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r155977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 183998050066 208971104256 :=
  path (face J) hinv route11r155977 (by decide +kernel)

/-- Row (2,11), `t = 156076 + 177147z`: buyer `184114835218 + 208971104256z`. -/
def route11r156076 : Chain :=
  ⟨⟨184114835218, 208971104256⟩, 17,
    [⟨⟨24245575003, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨114941985202, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨10775811115, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨136227538036, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨51085326763, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r156076_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184114835218 208971104256 :=
  path (face J) hinv route11r156076 (by decide +kernel)

/-- Row (2,11), `t = 156114 + 177147z`: buyer `184159661842 + 208971104256z`. -/
def route11r156114 : Chain :=
  ⟨⟨184159661842, 208971104256⟩, 17,
    [⟨⟨172454955355, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨97005912427, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨136260705547, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨102195529138, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨153293293684, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r156114_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184159661842 208971104256 :=
  path (face J) hinv route11r156114 (by decide +kernel)

/-- Row (2,11), `t = 156157 + 177147z`: buyer `184210386706 + 208971104256z`. -/
def route11r156157 : Chain :=
  ⟨⟨184210386706, 208971104256⟩, 17,
    [⟨⟨16172105275, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨21562807051, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨3194489899, 3623878656⟩, false, 27, 27⟩,
     ⟨⟨68149118539, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨76667758363, 86973087744⟩, true, 30, 30⟩], 17⟩

theorem row11r156157_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184210386706 208971104256 :=
  path (face J) hinv route11r156157 (by decide +kernel)

/-- Row (2,11), `t = 156579 + 177147z`: buyer `184708198162 + 208971104256z`. -/
def route11r156579 : Chain :=
  ⟨⟨184708198162, 208971104256⟩, 17,
    [⟨⟨97294853323, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨21621078514, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨21621078523, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨136666570411, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r156579_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184708198162 208971104256 :=
  path (face J) hinv route11r156579 (by decide +kernel)

/-- Row (2,11), `t = 156707 + 177147z`: buyer `184859193106 + 208971104256z`. -/
def route11r156707 : Chain :=
  ⟨⟨184859193106, 208971104256⟩, 17,
    [⟨⟨51291859627, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨136778292370, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨41079820690, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r156707_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184859193106 208971104256 :=
  path (face J) hinv route11r156707 (by decide +kernel)

/-- Row (2,11), `t = 156714 + 177147z`: buyer `184867450642 + 208971104256z`. -/
def route11r156714 : Chain :=
  ⟨⟨184867450642, 208971104256⟩, 17,
    [⟨⟨28852959826, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨18258513643, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨73034054578, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨136784402164, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r156714_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184867450642 208971104256 :=
  path (face J) hinv route11r156714 (by decide +kernel)

/-- Row (2,11), `t = 156750 + 177147z`: buyer `184909917970 + 208971104256z`. -/
def route11r156750 : Chain :=
  ⟨⟨184909917970, 208971104256⟩, 17,
    [⟨⟨97401109051, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨136815823963, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r156750_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 184909917970 208971104256 :=
  path (face J) hinv route11r156750 (by decide +kernel)

/-- Row (2,11), `t = 156898 + 177147z`: buyer `185084505874 + 208971104256z`. -/
def route11r156898 : Chain :=
  ⟨⟨185084505874, 208971104256⟩, 17,
    [⟨⟨115547345812, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨136945002475, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r156898_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185084505874 208971104256 :=
  path (face J) hinv route11r156898 (by decide +kernel)

/-- Row (2,11), `t = 156913 + 177147z`: buyer `185102200594 + 208971104256z`. -/
def route11r156913 : Chain :=
  ⟨⟨185102200594, 208971104256⟩, 17,
    [⟨⟨156179981746, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨68479047442, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r156913_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185102200594 208971104256 :=
  path (face J) hinv route11r156913 (by decide +kernel)

/-- Row (2,11), `t = 156950 + 177147z`: buyer `185145847570 + 208971104256z`. -/
def route11r156950 : Chain :=
  ⟨⟨185145847570, 208971104256⟩, 17,
    [⟨⟨65016923131, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨17123798683, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨28896410260, 32614907904⟩, false, 27, 27⟩,
     ⟨⟨41143521682, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r156950_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185145847570 208971104256 :=
  path (face J) hinv route11r156950 (by decide +kernel)

/-- Row (2,11), `t = 156957 + 177147z`: buyer `185154105106 + 208971104256z`. -/
def route11r156957 : Chain :=
  ⟨⟨185154105106, 208971104256⟩, 17,
    [⟨⟨34249124818, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨43346548594, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨136996499314, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r156957_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185154105106 208971104256 :=
  path (face J) hinv route11r156957 (by decide +kernel)

/-- Row (2,11), `t = 156980 + 177147z`: buyer `185181237010 + 208971104256z`. -/
def route11r156980 : Chain :=
  ⟨⟨185181237010, 208971104256⟩, 17,
    [⟨⟨17127071794, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨137016574354, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r156980_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185181237010 208971104256 :=
  path (face J) hinv route11r156980 (by decide +kernel)

/-- Row (2,11), `t = 157071 + 177147z`: buyer `185288584978 + 208971104256z`. -/
def route11r157071 : Chain :=
  ⟨⟨185288584978, 208971104256⟩, 17,
    [⟨⟨65067047659, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨34274000404, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨68548000843, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨77116500946, 86973087744⟩, false, 30, 30⟩], 17⟩

theorem row11r157071_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185288584978 208971104256 :=
  path (face J) hinv route11r157071 (by decide +kernel)

/-- Row (2,11), `t = 157097 + 177147z`: buyer `185319255826 + 208971104256z`. -/
def route11r157097 : Chain :=
  ⟨⟨185319255826, 208971104256⟩, 17,
    [⟨⟨82364113684, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨27454704562, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨27454704571, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨68559347602, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r157097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185319255826 208971104256 :=
  path (face J) hinv route11r157097 (by decide +kernel)

/-- Row (2,11), `t = 157260 + 177147z`: buyer `185511538450 + 208971104256z`. -/
def route11r157260 : Chain :=
  ⟨⟨185511538450, 208971104256⟩, 17,
    [⟨⟨57906970075, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨38604646747, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨65145341332, 73383542784⟩, false, 25, 25⟩,
     ⟨⟨38604646738, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨137260966132, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r157260_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185511538450 208971104256 :=
  path (face J) hinv route11r157260 (by decide +kernel)

/-- Row (2,11), `t = 157370 + 177147z`: buyer `185641299730 + 208971104256z`. -/
def route11r157370 : Chain :=
  ⟨⟨185641299730, 208971104256⟩, 17,
    [⟨⟨15470108308, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨5432575762, 6115295232⟩, true, 23, 23⟩,
     ⟨⟨2447419483, 2754990144⟩, false, 6, 6⟩,
     ⟨⟨86921212267, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨68678488594, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r157370_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185641299730 208971104256 :=
  path (face J) hinv route11r157370 (by decide +kernel)

/-- Row (2,11), `t = 157384 + 177147z`: buyer `185657814802 + 208971104256z`. -/
def route11r157384 : Chain :=
  ⟨⟨185657814802, 208971104256⟩, 17,
    [⟨⟨57952629874, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨25756724395, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨68684598388, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r157384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 185657814802 208971104256 :=
  path (face J) hinv route11r157384 (by decide +kernel)

/-- Row (2,11), `t = 157729 + 177147z`: buyer `186064793362 + 208971104256z`. -/
def route11r157729 : Chain :=
  ⟨⟨186064793362, 208971104256⟩, 17,
    [⟨⟨87119500843, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨68835161179, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r157729_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186064793362 208971104256 :=
  path (face J) hinv route11r157729 (by decide +kernel)

/-- Row (2,11), `t = 157776 + 177147z`: buyer `186120236818 + 208971104256z`. -/
def route11r157776 : Chain :=
  ⟨⟨186120236818, 208971104256⟩, 17,
    [⟨⟨65359095508, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨137711345266, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r157776_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186120236818 208971104256 :=
  path (face J) hinv route11r157776 (by decide +kernel)

/-- Row (2,11), `t = 157816 + 177147z`: buyer `186167422738 + 208971104256z`. -/
def route11r157816 : Chain :=
  ⟨⟨186167422738, 208971104256⟩, 17,
    [⟨⟨34436564587, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨12257937298, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨55160717842, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨98063498395, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r157816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186167422738 208971104256 :=
  path (face J) hinv route11r157816 (by decide +kernel)

/-- Row (2,11), `t = 157956 + 177147z`: buyer `186332573458 + 208971104256z`. -/
def route11r157956 : Chain :=
  ⟨⟨186332573458, 208971104256⟩, 17,
    [⟨⟨21811220299, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨862650802, 967458816⟩, false, 14, 14⟩,
     ⟨⟨68934227122, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨68934227131, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r157956_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186332573458 208971104256 :=
  path (face J) hinv route11r157956 (by decide +kernel)

/-- Row (2,11), `t = 157990 + 177147z`: buyer `186372681490 + 208971104256z`. -/
def route11r157990 : Chain :=
  ⟨⟨186372681490, 208971104256⟩, 17,
    [⟨⟨73628713675, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨137898130411, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r157990_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186372681490 208971104256 :=
  path (face J) hinv route11r157990 (by decide +kernel)

/-- Row (2,11), `t = 158005 + 177147z`: buyer `186390376210 + 208971104256z`. -/
def route11r158005 : Chain :=
  ⟨⟨186390376210, 208971104256⟩, 17,
    [⟨⟨157266879922, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨68955611410, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r158005_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186390376210 208971104256 :=
  path (face J) hinv route11r158005 (by decide +kernel)

/-- Row (2,11), `t = 158056 + 177147z`: buyer `186450538258 + 208971104256z`. -/
def route11r158056 : Chain :=
  ⟨⟨186450538258, 208971104256⟩, 17,
    [⟨⟨49106314603, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨103466802034, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨38800051147, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨137955737044, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r158056_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186450538258 208971104256 :=
  path (face J) hinv route11r158056 (by decide +kernel)

/-- Row (2,11), `t = 158115 + 177147z`: buyer `186520137490 + 208971104256z`. -/
def route11r158115 : Chain :=
  ⟨⟨186520137490, 208971104256⟩, 17,
    [⟨⟨174665405332, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨16374881755, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨138007233883, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r158115_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186520137490 208971104256 :=
  path (face J) hinv route11r158115 (by decide +kernel)

/-- Row (2,11), `t = 158150 + 177147z`: buyer `186561425170 + 208971104256z`. -/
def route11r158150 : Chain :=
  ⟨⟨186561425170, 208971104256⟩, 17,
    [⟨⟨82916188948, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨27638729650, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨27638729659, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨34509445714, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r158150_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186561425170 208971104256 :=
  path (face J) hinv route11r158150 (by decide +kernel)

/-- Row (2,11), `t = 158210 + 177147z`: buyer `186632204050 + 208971104256z`. -/
def route11r158210 : Chain :=
  ⟨⟨186632204050, 208971104256⟩, 17,
    [⟨⟨58256783083, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨69045076315, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨14564195794, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨41473823122, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r158210_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186632204050 208971104256 :=
  path (face J) hinv route11r158210 (by decide +kernel)

/-- Row (2,11), `t = 158388 + 177147z`: buyer `186842181394 + 208971104256z`. -/
def route11r158388 : Chain :=
  ⟨⟨186842181394, 208971104256⟩, 17,
    [⟨⟨138245515867, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r158388_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186842181394 208971104256 :=
  path (face J) hinv route11r158388 (by decide +kernel)

/-- Row (2,11), `t = 158416 + 177147z`: buyer `186875211538 + 208971104256z`. -/
def route11r158416 : Chain :=
  ⟨⟨186875211538, 208971104256⟩, 17,
    [⟨⟨157675959730, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨49218162706, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨138269954548, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨69134977522, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r158416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186875211538 208971104256 :=
  path (face J) hinv route11r158416 (by decide +kernel)

/-- Row (2,11), `t = 158442 + 177147z`: buyer `186905882386 + 208971104256z`. -/
def route11r158442 : Chain :=
  ⟨⟨186905882386, 208971104256⟩, 17,
    [⟨⟨155579229595, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨58342211092, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨34573162132, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨116684422228, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨51859743211, 57982058496⟩, true, 31, 31⟩], 17⟩

theorem row11r158442_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186905882386 208971104256 :=
  path (face J) hinv route11r158442 (by decide +kernel)

/-- Row (2,11), `t = 158476 + 177147z`: buyer `186945990418 + 208971104256z`. -/
def route11r158476 : Chain :=
  ⟨⟨186945990418, 208971104256⟩, 17,
    [⟨⟨73855206091, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨58354730740, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨69161162356, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r158476_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186945990418 208971104256 :=
  path (face J) hinv route11r158476 (by decide +kernel)

/-- Row (2,11), `t = 158480 + 177147z`: buyer `186950709010 + 208971104256z`. -/
def route11r158480 : Chain :=
  ⟨⟨186950709010, 208971104256⟩, 17,
    [⟨⟨155616543028, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨69162908050, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨138325815154, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨41544602002, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r158480_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 186950709010 208971104256 :=
  path (face J) hinv route11r158480 (by decide +kernel)

/-- Row (2,11), `t = 158602 + 177147z`: buyer `187094626066 + 208971104256z`. -/
def route11r158602 : Chain :=
  ⟨⟨187094626066, 208971104256⟩, 17,
    [⟨⟨24637975444, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨2737552843, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨138432301012, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r158602_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187094626066 208971104256 :=
  path (face J) hinv route11r158602 (by decide +kernel)

/-- Row (2,11), `t = 158661 + 177147z`: buyer `187164225298 + 208971104256z`. -/
def route11r158661 : Chain :=
  ⟨⟨187164225298, 208971104256⟩, 17,
    [⟨⟨138483797851, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r158661_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187164225298 208971104256 :=
  path (face J) hinv route11r158661 (by decide +kernel)

/-- Row (2,11), `t = 158821 + 177147z`: buyer `187352968978 + 208971104256z`. -/
def route11r158821 : Chain :=
  ⟨⟨187352968978, 208971104256⟩, 17,
    [⟨⟨175445304283, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨8663965588, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨69311725147, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r158821_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187352968978 208971104256 :=
  path (face J) hinv route11r158821 (by decide +kernel)

/-- Row (2,11), `t = 158844 + 177147z`: buyer `187380100882 + 208971104256z`. -/
def route11r158844 : Chain :=
  ⟨⟨187380100882, 208971104256⟩, 17,
    [⟨⟨155973966004, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨4332610162, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨16450379227, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨69321762667, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r158844_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187380100882 208971104256 :=
  path (face J) hinv route11r158844 (by decide +kernel)

/-- Row (2,11), `t = 158868 + 177147z`: buyer `187408412434 + 208971104256z`. -/
def route11r158868 : Chain :=
  ⟨⟨187408412434, 208971104256⟩, 17,
    [⟨⟨65811458962, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨138664473202, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r158868_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187408412434 208971104256 :=
  path (face J) hinv route11r158868 (by decide +kernel)

/-- Row (2,11), `t = 158911 + 177147z`: buyer `187459137298 + 208971104256z`. -/
def route11r158911 : Chain :=
  ⟨⟨187459137298, 208971104256⟩, 17,
    [⟨⟨148115861524, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨514291186, 573308928⟩, true, 18, 18⟩,
     ⟨⟨138702004795, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r158911_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187459137298 208971104256 :=
  path (face J) hinv route11r158911 (by decide +kernel)

/-- Row (2,11), `t = 159022 + 177147z`: buyer `187590078226 + 208971104256z`. -/
def route11r159022 : Chain :=
  ⟨⟨187590078226, 208971104256⟩, 17,
    [⟨⟨19518593716, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨69399444340, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r159022_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187590078226 208971104256 :=
  path (face J) hinv route11r159022 (by decide +kernel)

/-- Row (2,11), `t = 159235 + 177147z`: buyer `187841343250 + 208971104256z`. -/
def route11r159235 : Chain :=
  ⟨⟨187841343250, 208971104256⟩, 17,
    [⟨⟨104238600715, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨43975659691, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨17373100123, 19327352832⟩, true, 31, 31⟩], 17⟩

theorem row11r159235_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 187841343250 208971104256 :=
  path (face J) hinv route11r159235 (by decide +kernel)

/-- Row (2,11), `t = 159390 + 177147z`: buyer `188024188690 + 208971104256z`. -/
def route11r159390 : Chain :=
  ⟨⟨188024188690, 208971104256⟩, 17,
    [⟨⟨58691287675, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨69560044651, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r159390_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188024188690 208971104256 :=
  path (face J) hinv route11r159390 (by decide +kernel)

/-- Row (2,11), `t = 159414 + 177147z`: buyer `188052500242 + 208971104256z`. -/
def route11r159414 : Chain :=
  ⟨⟨188052500242, 208971104256⟩, 17,
    [⟨⟨176100375115, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨24764115250, 27518828544⟩, false, 22, 22⟩,
     ⟨⟨41789444491, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨29350062523, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨34785259291, 38654705664⟩, true, 32, 32⟩], 17⟩

theorem row11r159414_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188052500242 208971104256 :=
  path (face J) hinv route11r159414 (by decide +kernel)

/-- Row (2,11), `t = 159444 + 177147z`: buyer `188087889682 + 208971104256z`. -/
def route11r159444 : Chain :=
  ⟨⟨188087889682, 208971104256⟩, 17,
    [⟨⟨52187708251, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨1548048475, 1719926784⟩, true, 18, 18⟩,
     ⟨⟨139167222004, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r159444_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188087889682 208971104256 :=
  path (face J) hinv route11r159444 (by decide +kernel)

/-- Row (2,11), `t = 159508 + 177147z`: buyer `188163387154 + 208971104256z`. -/
def route11r159508 : Chain :=
  ⟨⟨188163387154, 208971104256⟩, 17,
    [⟨⟨111504229426, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨4350721330, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨27876057364, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨69611541490, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r159508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188163387154 208971104256 :=
  path (face J) hinv route11r159508 (by decide +kernel)

/-- Row (2,11), `t = 159640 + 177147z`: buyer `188319100690 + 208971104256z`. -/
def route11r159640 : Chain :=
  ⟨⟨188319100690, 208971104256⟩, 17,
    [⟨⟨148795338772, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨516650482, 573308928⟩, true, 18, 18⟩,
     ⟨⟨69669148123, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r159640_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188319100690 208971104256 :=
  path (face J) hinv route11r159640 (by decide +kernel)

/-- Row (2,11), `t = 159760 + 177147z`: buyer `188460658450 + 208971104256z`. -/
def route11r159760 : Chain :=
  ⟨⟨188460658450, 208971104256⟩, 17,
    [⟨⟨17430379444, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨5515081012, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨139443035572, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨99271457947, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r159760_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188460658450 208971104256 :=
  path (face J) hinv route11r159760 (by decide +kernel)

/-- Row (2,11), `t = 159816 + 177147z`: buyer `188526718738 + 208971104256z`. -/
def route11r159816 : Chain :=
  ⟨⟨188526718738, 208971104256⟩, 17,
    [⟨⟨22068056692, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨19616050450, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨34872978484, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r159816_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188526718738 208971104256 :=
  path (face J) hinv route11r159816 (by decide +kernel)

/-- Row (2,11), `t = 159855 + 177147z`: buyer `188572725010 + 208971104256z`. -/
def route11r159855 : Chain :=
  ⟨⟨188572725010, 208971104256⟩, 17,
    [⟨⟨99330488875, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨19620837307, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨52322232754, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨139525954219, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r159855_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188572725010 208971104256 :=
  path (face J) hinv route11r159855 (by decide +kernel)

/-- Row (2,11), `t = 159954 + 177147z`: buyer `188689510162 + 208971104256z`. -/
def route11r159954 : Chain :=
  ⟨⟨188689510162, 208971104256⟩, 17,
    [⟨⟨34903091035, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨139612364146, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨18636001003, 20639121408⟩, true, 20, 20⟩,
     ⟨⟨74544004018, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨49696002676, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r159954_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188689510162 208971104256 :=
  path (face J) hinv route11r159954 (by decide +kernel)

/-- Row (2,11), `t = 160054 + 177147z`: buyer `188807474962 + 208971104256z`. -/
def route11r160054 : Chain :=
  ⟨⟨188807474962, 208971104256⟩, 17,
    [⟨⟨117871577074, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨52387367572, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨149181214834, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨176807365723, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨69849823474, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r160054_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188807474962 208971104256 :=
  path (face J) hinv route11r160054 (by decide +kernel)

/-- Row (2,11), `t = 160089 + 177147z`: buyer `188848762642 + 208971104256z`. -/
def route11r160089 : Chain :=
  ⟨⟨188848762642, 208971104256⟩, 17,
    [⟨⟨111910377835, 123834728448⟩, false, 21, 21⟩,
     ⟨⟨78598235188, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨34932548980, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r160089_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188848762642 208971104256 :=
  path (face J) hinv route11r160089 (by decide +kernel)

/-- Row (2,11), `t = 160143 + 177147z`: buyer `188912463634 + 208971104256z`. -/
def route11r160143 : Chain :=
  ⟨⟨188912463634, 208971104256⟩, 17,
    [⟨⟨22113210187, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨17472165931, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨17472166075, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨69888664306, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r160143_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 188912463634 208971104256 :=
  path (face J) hinv route11r160143 (by decide +kernel)

/-- Row (2,11), `t = 160273 + 177147z`: buyer `189065817874 + 208971104256z`. -/
def route11r160273 : Chain :=
  ⟨⟨189065817874, 208971104256⟩, 17,
    [⟨⟨149385337579, 165112971264⟩, false, 23, 23⟩,
     ⟨⟨56019501586, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨139890796210, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨19672143220, 21743271936⟩, false, 28, 28⟩], 17⟩

theorem row11r160273_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189065817874 208971104256 :=
  path (face J) hinv route11r160273 (by decide +kernel)

/-- Row (2,11), `t = 160279 + 177147z`: buyer `189072895762 + 208971104256z`. -/
def route11r160279 : Chain :=
  ⟨⟨189072895762, 208971104256⟩, 17,
    [⟨⟨33197984434, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨34974008299, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r160279_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189072895762 208971104256 :=
  path (face J) hinv route11r160279 (by decide +kernel)

/-- Row (2,11), `t = 160362 + 177147z`: buyer `189170806546 + 208971104256z`. -/
def route11r160362 : Chain :=
  ⟨⟨189170806546, 208971104256⟩, 17,
    [⟨⟨157464537643, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨34992119476, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r160362_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189170806546 208971104256 :=
  path (face J) hinv route11r160362 (by decide +kernel)

/-- Row (2,11), `t = 160459 + 177147z`: buyer `189285232402 + 208971104256z`. -/
def route11r160459 : Chain :=
  ⟨⟨189285232402, 208971104256⟩, 17,
    [⟨⟨159709414834, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨24926450356, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨259650523, 286654464⟩, false, 17, 17⟩,
     ⟨⟨70026571099, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r160459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189285232402 208971104256 :=
  path (face J) hinv route11r160459 (by decide +kernel)

/-- Row (2,11), `t = 160485 + 177147z`: buyer `189315903250 + 208971104256z`. -/
def route11r160485 : Chain :=
  ⟨⟨189315903250, 208971104256⟩, 17,
    [⟨⟨44320869883, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨56093600971, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨70037917867, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨118188986482, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨157585315186, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r160485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189315903250 208971104256 :=
  path (face J) hinv route11r160485 (by decide +kernel)

/-- Row (2,11), `t = 160549 + 177147z`: buyer `189391400722 + 208971104256z`. -/
def route11r160549 : Chain :=
  ⟨⟨189391400722, 208971104256⟩, 17,
    [⟨⟨159798994354, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨140131696690, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨140131696843, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨105098772628, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨35032924180, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨140131696699, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r160549_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189391400722 208971104256 :=
  path (face J) hinv route11r160549 (by decide +kernel)

/-- Row (2,11), `t = 160674 + 177147z`: buyer `189538856722 + 208971104256z`. -/
def route11r160674 : Chain :=
  ⟨⟨189538856722, 208971104256⟩, 17,
    [⟨⟨140240800171, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r160674_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189538856722 208971104256 :=
  path (face J) hinv route11r160674 (by decide +kernel)

/-- Row (2,11), `t = 160763 + 177147z`: buyer `189643845394 + 208971104256z`. -/
def route11r160763 : Chain :=
  ⟨⟨189643845394, 208971104256⟩, 17,
    [⟨⟨15803653780, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨31607307595, 34828517376⟩, false, 16, 16⟩,
     ⟨⟨59196859570, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨140318481844, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r160763_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189643845394 208971104256 :=
  path (face J) hinv route11r160763 (by decide +kernel)

/-- Row (2,11), `t = 160799 + 177147z`: buyer `189686312722 + 208971104256z`. -/
def route11r160799 : Chain :=
  ⟨⟨189686312722, 208971104256⟩, 17,
    [⟨⟨15807192724, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨70174951732, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨140349903643, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r160799_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189686312722 208971104256 :=
  path (face J) hinv route11r160799 (by decide +kernel)

/-- Row (2,11), `t = 160936 + 177147z`: buyer `189847924498 + 208971104256z`. -/
def route11r160936 : Chain :=
  ⟨⟨189847924498, 208971104256⟩, 17,
    [⟨⟨150003298324, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨11111355442, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨70234740667, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨70234740523, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r160936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189847924498 208971104256 :=
  path (face J) hinv route11r160936 (by decide +kernel)

/-- Row (2,11), `t = 161013 + 177147z`: buyer `189938757394 + 208971104256z`. -/
def route11r161013 : Chain :=
  ⟨⟨189938757394, 208971104256⟩, 17,
    [⟨⟨22233343339, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨88933373362, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨140536688788, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r161013_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 189938757394 208971104256 :=
  path (face J) hinv route11r161013 (by decide +kernel)

/-- Row (2,11), `t = 161083 + 177147z`: buyer `190021332754 + 208971104256z`. -/
def route11r161083 : Chain :=
  ⟨⟨190021332754, 208971104256⟩, 17,
    [⟨⟨177944073778, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨35149446667, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨14828672818, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨118629382555, 130459631616⟩, true, 29, 29⟩], 17⟩

theorem row11r161083_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190021332754 208971104256 :=
  path (face J) hinv route11r161083 (by decide +kernel)

/-- Row (2,11), `t = 161098 + 177147z`: buyer `190039027474 + 208971104256z`. -/
def route11r161098 : Chain :=
  ⟨⟨190039027474, 208971104256⟩, 17,
    [⟨⟨50051431090, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨79093619515, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨22245080491, 24461180928⟩, true, 25, 25⟩,
     ⟨⟨35152719787, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r161098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190039027474 208971104256 :=
  path (face J) hinv route11r161098 (by decide +kernel)

/-- Row (2,11), `t = 161160 + 177147z`: buyer `190112165650 + 208971104256z`. -/
def route11r161160 : Chain :=
  ⟨⟨190112165650, 208971104256⟩, 17,
    [⟨⟨19781014843, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨412104475, 452984832⟩, false, 24, 24⟩,
     ⟨⟨52749373780, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨70332497236, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r161160_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190112165650 208971104256 :=
  path (face J) hinv route11r161160 (by decide +kernel)

/-- Row (2,11), `t = 161299 + 177147z`: buyer `190276136722 + 208971104256z`. -/
def route11r161299 : Chain :=
  ⟨⟨190276136722, 208971104256⟩, 17,
    [⟨⟨14848556923, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨6264234955, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨17598289618, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨140786317531, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r161299_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190276136722 208971104256 :=
  path (face J) hinv route11r161299 (by decide +kernel)

/-- Row (2,11), `t = 161309 + 177147z`: buyer `190287933202 + 208971104256z`. -/
def route11r161309 : Chain :=
  ⟨⟨190287933202, 208971104256⟩, 17,
    [⟨⟨84572414740, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨17599380724, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨140795045812, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r161309_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190287933202 208971104256 :=
  path (face J) hinv route11r161309 (by decide +kernel)

/-- Row (2,11), `t = 161395 + 177147z`: buyer `190389382930 + 208971104256z`. -/
def route11r161395 : Chain :=
  ⟨⟨190389382930, 208971104256⟩, 17,
    [⟨⟨140870108971, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨158478872626, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r161395_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190389382930 208971104256 :=
  path (face J) hinv route11r161395 (by decide +kernel)

/-- Row (2,11), `t = 161552 + 177147z`: buyer `190574587666 + 208971104256z`. -/
def route11r161552 : Chain :=
  ⟨⟨190574587666, 208971104256⟩, 17,
    [⟨⟨84699816724, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨28233272242, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨28233272251, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨141007142962, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r161552_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190574587666 208971104256 :=
  path (face J) hinv route11r161552 (by decide +kernel)

/-- Row (2,11), `t = 161908 + 177147z`: buyer `190994542354 + 208971104256z`. -/
def route11r161908 : Chain :=
  ⟨⟨190994542354, 208971104256⟩, 17,
    [⟨⟨25151544667, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨141317869627, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨35329467403, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨7073872084, 7739670528⟩, true, 17, 17⟩,
     ⟨⟨35329467412, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r161908_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 190994542354 208971104256 :=
  path (face J) hinv route11r161908 (by decide +kernel)

/-- Row (2,11), `t = 162079 + 177147z`: buyer `191196262162 + 208971104256z`. -/
def route11r162079 : Chain :=
  ⟨⟨191196262162, 208971104256⟩, 17,
    [⟨⟨89522163883, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨75534325876, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨141467123188, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨134283245851, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r162079_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191196262162 208971104256 :=
  path (face J) hinv route11r162079 (by decide +kernel)

/-- Row (2,11), `t = 162151 + 177147z`: buyer `191281196818 + 208971104256z`. -/
def route11r162151 : Chain :=
  ⟨⟨191281196818, 208971104256⟩, 17,
    [⟨⟨134342898139, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨70764983380, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨26536868722, 28991029248⟩, false, 30, 30⟩,
     ⟨⟨106147475092, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨159221212651, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r162151_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191281196818 208971104256 :=
  path (face J) hinv route11r162151 (by decide +kernel)

/-- Row (2,11), `t = 162223 + 177147z`: buyer `191366131474 + 208971104256z`. -/
def route11r162223 : Chain :=
  ⟨⟨191366131474, 208971104256⟩, 17,
    [⟨⟨59734466875, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨79645955851, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨1575029899, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨17699101300, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r162223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191366131474 208971104256 :=
  path (face J) hinv route11r162223 (by decide +kernel)

/-- Row (2,11), `t = 162325 + 177147z`: buyer `191486455570 + 208971104256z`. -/
def route11r162325 : Chain :=
  ⟨⟨191486455570, 208971104256⟩, 17,
    [⟨⟨35420459698, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2801813707, 3057647616⟩, false, 22, 22⟩,
     ⟨⟨35420459707, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨179316077275, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r162325_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191486455570 208971104256 :=
  path (face J) hinv route11r162325 (by decide +kernel)

/-- Row (2,11), `t = 162378 + 177147z`: buyer `191548976914 + 208971104256z`. -/
def route11r162378 : Chain :=
  ⟨⟨191548976914, 208971104256⟩, 17,
    [⟨⟨100898226523, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨4982628466, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨141728098708, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r162378_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191548976914 208971104256 :=
  path (face J) hinv route11r162378 (by decide +kernel)

/-- Row (2,11), `t = 162384 + 177147z`: buyer `191556054802 + 208971104256z`. -/
def route11r162384 : Chain :=
  ⟨⟨191556054802, 208971104256⟩, 17,
    [⟨⟨70866667819, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨886833586, 967458816⟩, false, 14, 14⟩,
     ⟨⟨75676466098, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨50450977396, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r162384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191556054802 208971104256 :=
  path (face J) hinv route11r162384 (by decide +kernel)

/-- Row (2,11), `t = 162408 + 177147z`: buyer `191584366354 + 208971104256z`. -/
def route11r162408 : Chain :=
  ⟨⟨191584366354, 208971104256⟩, 17,
    [⟨⟨35438570875, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨37843825492, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨2491774507, 2717908992⟩, false, 25, 25⟩,
     ⟨⟨67277911915, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r162408_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191584366354 208971104256 :=
  path (face J) hinv route11r162408 (by decide +kernel)

/-- Row (2,11), `t = 162574 + 177147z`: buyer `191780187922 + 208971104256z`. -/
def route11r162574 : Chain :=
  ⟨⟨191780187922, 208971104256⟩, 17,
    [⟨⟨29931856786, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨16836669460, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨119727427348, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨70949586475, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r162574_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191780187922 208971104256 :=
  path (face J) hinv route11r162574 (by decide +kernel)

/-- Row (2,11), `t = 162621 + 177147z`: buyer `191835631378 + 208971104256z`. -/
def route11r162621 : Chain :=
  ⟨⟨191835631378, 208971104256⟩, 17,
    [⟨⟨53227573435, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨141940195858, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r162621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191835631378 208971104256 :=
  path (face J) hinv route11r162621 (by decide +kernel)

/-- Row (2,11), `t = 162664 + 177147z`: buyer `191886356242 + 208971104256z`. -/
def route11r162664 : Chain :=
  ⟨⟨191886356242, 208971104256⟩, 17,
    [⟨⟨119793707506, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨151613911252, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨141977727451, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r162664_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 191886356242 208971104256 :=
  path (face J) hinv route11r162664 (by decide +kernel)

/-- Row (2,11), `t = 163042 + 177147z`: buyer `192332263186 + 208971104256z`. -/
def route11r163042 : Chain :=
  ⟨⟨192332263186, 208971104256⟩, 17,
    [⟨⟨50655410866, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨71153828146, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨17371540, 18874368⟩, true, 21, 21⟩,
     ⟨⟨17788457044, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r163042_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192332263186 208971104256 :=
  path (face J) hinv route11r163042 (by decide +kernel)

/-- Row (2,11), `t = 163095 + 177147z`: buyer `192394784530 + 208971104256z`. -/
def route11r163095 : Chain :=
  ⟨⟨192394784530, 208971104256⟩, 17,
    [⟨⟨45041668795, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨3562866379, 3869835264⟩, true, 16, 16⟩,
     ⟨⟨40037038939, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨142353916210, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨152015632219, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r163095_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192394784530 208971104256 :=
  path (face J) hinv route11r163095 (by decide +kernel)

/-- Row (2,11), `t = 163120 + 177147z`: buyer `192424275730 + 208971104256z`. -/
def route11r163120 : Chain :=
  ⟨⟨192424275730, 208971104256⟩, 17,
    [⟨⟨162357982642, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨57014600212, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨71187868459, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨45048573010, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r163120_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192424275730 208971104256 :=
  path (face J) hinv route11r163120 (by decide +kernel)

/-- Row (2,11), `t = 163174 + 177147z`: buyer `192487976722 + 208971104256z`. -/
def route11r163174 : Chain :=
  ⟨⟨192487976722, 208971104256⟩, 17,
    [⟨⟨162411730354, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨57033474580, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨53408576116, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨142422869620, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r163174_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192487976722 208971104256 :=
  path (face J) hinv route11r163174 (by decide +kernel)

/-- Row (2,11), `t = 163416 + 177147z`: buyer `192773451538 + 208971104256z`. -/
def route11r163416 : Chain :=
  ⟨⟨192773451538, 208971104256⟩, 17,
    [⟨⟨33847739083, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨71317046971, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r163416_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192773451538 208971104256 :=
  path (face J) hinv route11r163416 (by decide +kernel)

/-- Row (2,11), `t = 163511 + 177147z`: buyer `192885518098 + 208971104256z`. -/
def route11r163511 : Chain :=
  ⟨⟨192885518098, 208971104256⟩, 17,
    [⟨⟨20069579890, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨17839626571, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨90313109524, 97844723712⟩, false, 27, 27⟩,
     ⟨⟨42863448466, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r163511_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192885518098 208971104256 :=
  path (face J) hinv route11r163511 (by decide +kernel)

/-- Row (2,11), `t = 163546 + 177147z`: buyer `192926805778 + 208971104256z`. -/
def route11r163546 : Chain :=
  ⟨⟨192926805778, 208971104256⟩, 17,
    [⟨⟨101623996459, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨96463402930, 104485552128⟩, false, 16, 16⟩,
     ⟨⟨53530335604, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨35686890388, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r163546_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 192926805778 208971104256 :=
  path (face J) hinv route11r163546 (by decide +kernel)

/-- Row (2,11), `t = 163621 + 177147z`: buyer `193015279378 + 208971104256z`. -/
def route11r163621 : Chain :=
  ⟨⟨193015279378, 208971104256⟩, 17,
    [⟨⟨4462906987, 4831838208⟩, true, 29, 29⟩,
     ⟨⟨142813023634, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨180747733042, 195689447424⟩, false, 28, 28⟩], 17⟩

theorem row11r163621_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193015279378 208971104256 :=
  path (face J) hinv route11r163621 (by decide +kernel)

/-- Row (2,11), `t = 163756 + 177147z`: buyer `193174531858 + 208971104256z`. -/
def route11r163756 : Chain :=
  ⟨⟨193174531858, 208971104256⟩, 17,
    [⟨⟨135672647851, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨16959080980, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨142930855387, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r163756_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193174531858 208971104256 :=
  path (face J) hinv route11r163756 (by decide +kernel)

/-- Row (2,11), `t = 163789 + 177147z`: buyer `193213460242 + 208971104256z`. -/
def route11r163789 : Chain :=
  ⟨⟨193213460242, 208971104256⟩, 17,
    [⟨⟨101774991403, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨142959658699, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r163789_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193213460242 208971104256 :=
  path (face J) hinv route11r163789 (by decide +kernel)

/-- Row (2,11), `t = 163861 + 177147z`: buyer `193298394898 + 208971104256z`. -/
def route11r163861 : Chain :=
  ⟨⟨193298394898, 208971104256⟩, 17,
    [⟨⟨80450157547, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨71511250708, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨17877812788, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r163861_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193298394898 208971104256 :=
  path (face J) hinv route11r163861 (by decide +kernel)

/-- Row (2,11), `t = 163986 + 177147z`: buyer `193445850898 + 208971104256z`. -/
def route11r163986 : Chain :=
  ⟨⟨193445850898, 208971104256⟩, 17,
    [⟨⟨101897402923, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨71565802939, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨135863203924, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨152846104411, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r163986_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193445850898 208971104256 :=
  path (face J) hinv route11r163986 (by decide +kernel)

/-- Row (2,11), `t = 164189 + 177147z`: buyer `193685319442 + 208971104256z`. -/
def route11r164189 : Chain :=
  ⟨⟨193685319442, 208971104256⟩, 17,
    [⟨⟨172164728395, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨71654394907, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r164189_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193685319442 208971104256 :=
  path (face J) hinv route11r164189 (by decide +kernel)

/-- Row (2,11), `t = 164236 + 177147z`: buyer `193740762898 + 208971104256z`. -/
def route11r164236 : Chain :=
  ⟨⟨193740762898, 208971104256⟩, 17,
    [⟨⟨68035165003, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨35837453170, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨143349812722, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r164236_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193740762898 208971104256 :=
  path (face J) hinv route11r164236 (by decide +kernel)

/-- Row (2,11), `t = 164365 + 177147z`: buyer `193892937490 + 208971104256z`. -/
def route11r164365 : Chain :=
  ⟨⟨193892937490, 208971104256⟩, 17,
    [⟨⟨181569609451, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨8511075442, 9172942848⟩, true, 22, 22⟩,
     ⟨⟨10087200523, 10871635968⟩, false, 27, 27⟩,
     ⟨⟨35865601876, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r164365_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 193892937490 208971104256 :=
  path (face J) hinv route11r164365 (by decide +kernel)

/-- Row (2,11), `t = 164485 + 177147z`: buyer `194034495250 + 208971104256z`. -/
def route11r164485 : Chain :=
  ⟨⟨194034495250, 208971104256⟩, 17,
    [⟨⟨45425542555, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨71783573419, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r164485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194034495250 208971104256 :=
  path (face J) hinv route11r164485 (by decide +kernel)

/-- Row (2,11), `t = 164512 + 177147z`: buyer `194066345746 + 208971104256z`. -/
def route11r164512 : Chain :=
  ⟨⟨194066345746, 208971104256⟩, 17,
    [⟨⟨35897678290, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨2839562443, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨80769776203, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨181731996379, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r164512_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194066345746 208971104256 :=
  path (face J) hinv route11r164512 (by decide +kernel)

/-- Row (2,11), `t = 164606 + 177147z`: buyer `194177232658 + 208971104256z`. -/
def route11r164606 : Chain :=
  ⟨⟨194177232658, 208971104256⟩, 17,
    [⟨⟨16181436052, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨45458958907, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨21575248075, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨71836379506, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨161631853876, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r164606_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194177232658 208971104256 :=
  path (face J) hinv route11r164606 (by decide +kernel)

/-- Row (2,11), `t = 164689 + 177147z`: buyer `194275143442 + 208971104256z`. -/
def route11r164689 : Chain :=
  ⟨⟨194275143442, 208971104256⟩, 17,
    [⟨⟨153501347899, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨71872601851, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r164689_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194275143442 208971104256 :=
  path (face J) hinv route11r164689 (by decide +kernel)

/-- Row (2,11), `t = 164743 + 177147z`: buyer `194338844434 + 208971104256z`. -/
def route11r164743 : Chain :=
  ⟨⟨194338844434, 208971104256⟩, 17,
    [⟨⟨163973399986, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨181987175755, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨1599496651, 1719926784⟩, false, 18, 18⟩,
     ⟨⟨143792336404, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r164743_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194338844434 208971104256 :=
  path (face J) hinv route11r164743 (by decide +kernel)

/-- Row (2,11), `t = 164805 + 177147z`: buyer `194411982610 + 208971104256z`. -/
def route11r164805 : Chain :=
  ⟨⟨194411982610, 208971104256⟩, 17,
    [⟨⟨34135437268, 36691771392⟩, true, 24, 24⟩,
     ⟨⟨161827258132, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨143846451730, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r164805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194411982610 208971104256 :=
  path (face J) hinv route11r164805 (by decide +kernel)

/-- Row (2,11), `t = 164936 + 177147z`: buyer `194566516498 + 208971104256z`. -/
def route11r164936 : Chain :=
  ⟨⟨194566516498, 208971104256⟩, 17,
    [⟨⟨86474007316, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨600513940, 644972544⟩, true, 15, 15⟩,
     ⟨⟨4270321684, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨71980396084, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r164936_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194566516498 208971104256 :=
  path (face J) hinv route11r164936 (by decide +kernel)

/-- Row (2,11), `t = 165062 + 177147z`: buyer `194715152146 + 208971104256z`. -/
def route11r165062 : Chain :=
  ⟨⟨194715152146, 208971104256⟩, 17,
    [⟨⟨86540067604, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨81039807316, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨144070768468, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r165062_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194715152146 208971104256 :=
  path (face J) hinv route11r165062 (by decide +kernel)

/-- Row (2,11), `t = 165069 + 177147z`: buyer `194723409682 + 208971104256z`. -/
def route11r165069 : Chain :=
  ⟨⟨194723409682, 208971104256⟩, 17,
    [⟨⟨144076878235, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨121564866034, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r165069_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194723409682 208971104256 :=
  path (face J) hinv route11r165069 (by decide +kernel)

/-- Row (2,11), `t = 165223 + 177147z`: buyer `194905075474 + 208971104256z`. -/
def route11r165223 : Chain :=
  ⟨⟨194905075474, 208971104256⟩, 17,
    [⟨⟨164451157426, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨25666511995, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨102666047986, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨68444031988, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨144211293739, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r165223_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 194905075474 208971104256 :=
  path (face J) hinv route11r165223 (by decide +kernel)

/-- Row (2,11), `t = 165335 + 177147z`: buyer `195037196050 + 208971104256z`. -/
def route11r165335 : Chain :=
  ⟨⟨195037196050, 208971104256⟩, 17,
    [⟨⟨16253099668, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨19262932939, 20639121408⟩, false, 20, 20⟩,
     ⟨⟨7610047579, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨20293459732, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨144309050452, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r165335_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195037196050 208971104256 :=
  path (face J) hinv route11r165335 (by decide +kernel)

/-- Row (2,11), `t = 165381 + 177147z`: buyer `195091459858 + 208971104256z`. -/
def route11r165381 : Chain :=
  ⟨⟨195091459858, 208971104256⟩, 17,
    [⟨⟨72174600244, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36087299956, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨91345978459, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r165381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195091459858 208971104256 :=
  path (face J) hinv route11r165381 (by decide +kernel)

/-- Row (2,11), `t = 165457 + 177147z`: buyer `195181113106 + 208971104256z`. -/
def route11r165457 : Chain :=
  ⟨⟨195181113106, 208971104256⟩, 17,
    [⟨⟨182775911986, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨40616869330, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨72207767764, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨36103883860, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r165457_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195181113106 208971104256 :=
  path (face J) hinv route11r165457 (by decide +kernel)

/-- Row (2,11), `t = 165526 + 177147z`: buyer `195262508818 + 208971104256z`. -/
def route11r165526 : Chain :=
  ⟨⟨195262508818, 208971104256⟩, 17,
    [⟨⟨18059470066, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨81267615307, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨91426067227, 97844723712⟩, true, 27, 27⟩], 17⟩

theorem row11r165526_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195262508818 208971104256 :=
  path (face J) hinv route11r165526 (by decide +kernel)

/-- Row (2,11), `t = 165592 + 177147z`: buyer `195340365586 + 208971104256z`. -/
def route11r165592 : Chain :=
  ⟨⟨195340365586, 208971104256⟩, 17,
    [⟨⟨36133341787, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨91462521403, 97844723712⟩, true, 27, 27⟩,
     ⟨⟨12861917074, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨57878626834, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨102895336603, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r165592_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195340365586 208971104256 :=
  path (face J) hinv route11r165592 (by decide +kernel)

/-- Row (2,11), `t = 165709 + 177147z`: buyer `195478384402 + 208971104256z`. -/
def route11r165709 : Chain :=
  ⟨⟨195478384402, 208971104256⟩, 17,
    [⟨⟨164934886834, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨25742009467, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨15254524018, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨2860223275, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨72317744020, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r165709_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195478384402 208971104256 :=
  path (face J) hinv route11r165709 (by decide +kernel)

/-- Row (2,11), `t = 165835 + 177147z`: buyer `195627020050 + 208971104256z`. -/
def route11r165835 : Chain :=
  ⟨⟨195627020050, 208971104256⟩, 17,
    [⟨⟨68697554347, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨72372732148, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨144745464340, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r165835_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195627020050 208971104256 :=
  path (face J) hinv route11r165835 (by decide +kernel)

/-- Row (2,11), `t = 166053 + 177147z`: buyer `195884183314 + 208971104256z`. -/
def route11r166053 : Chain :=
  ⟨⟨195884183314, 208971104256⟩, 17,
    [⟨⟨144935740756, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨1433080468, 1528823808⟩, false, 21, 21⟩,
     ⟨⟨34393930516, 36691771392⟩, false, 24, 24⟩,
     ⟨⟨191293147, 204073344⟩, true, 7, 7⟩,
     ⟨⟨68787861355, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r166053_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 195884183314 208971104256 :=
  path (face J) hinv route11r166053 (by decide +kernel)

/-- Row (2,11), `t = 166167 + 177147z`: buyer `196018663186 + 208971104256z`. -/
def route11r166167 : Chain :=
  ⟨⟨196018663186, 208971104256⟩, 17,
    [⟨⟨137670172219, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨145035243163, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r166167_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196018663186 208971104256 :=
  path (face J) hinv route11r166167 (by decide +kernel)

/-- Row (2,11), `t = 166255 + 177147z`: buyer `196122472210 + 208971104256z`. -/
def route11r166255 : Chain :=
  ⟨⟨196122472210, 208971104256⟩, 17,
    [⟨⟨165478335922, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨122438293876, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨72556026004, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r166255_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196122472210 208971104256 :=
  path (face J) hinv route11r166255 (by decide +kernel)

/-- Row (2,11), `t = 166315 + 177147z`: buyer `196193251090 + 208971104256z`. -/
def route11r166315 : Chain :=
  ⟨⟨196193251090, 208971104256⟩, 17,
    [⟨⟨38754222427, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨183723721138, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨45930930292, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨145164421675, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r166315_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196193251090 208971104256 :=
  path (face J) hinv route11r166315 (by decide +kernel)

/-- Row (2,11), `t = 166381 + 177147z`: buyer `196271107858 + 208971104256z`. -/
def route11r166381 : Chain :=
  ⟨⟨196271107858, 208971104256⟩, 17,
    [⟨⟨165603747250, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨145222028299, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨40843695538, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨145222028308, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r166381_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196271107858 208971104256 :=
  path (face J) hinv route11r166381 (by decide +kernel)

/-- Row (2,11), `t = 166535 + 177147z`: buyer `196452773650 + 208971104256z`. -/
def route11r166535 : Chain :=
  ⟨⟨196452773650, 208971104256⟩, 17,
    [⟨⟨16371064468, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨72678221938, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨109017332884, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨55252342612, 58773123072⟩, true, 12, 12⟩,
     ⟨⟨43656171922, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r166535_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196452773650 208971104256 :=
  path (face J) hinv route11r166535 (by decide +kernel)

/-- Row (2,11), `t = 166542 + 177147z`: buyer `196461031186 + 208971104256z`. -/
def route11r166542 : Chain :=
  ⟨⟨196461031186, 208971104256⟩, 17,
    [⟨⟨163532872747, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨909541810, 967458816⟩, false, 14, 14⟩,
     ⟨⟨145362553579, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r166542_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196461031186 208971104256 :=
  path (face J) hinv route11r166542 (by decide +kernel)

/-- Row (2,11), `t = 166677 + 177147z`: buyer `196620283666 + 208971104256z`. -/
def route11r166677 : Chain :=
  ⟨⟨196620283666, 208971104256⟩, 17,
    [⟨⟨69046354738, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨25892383051, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨145480385332, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r166677_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196620283666 208971104256 :=
  path (face J) hinv route11r166677 (by decide +kernel)

/-- Row (2,11), `t = 166699 + 177147z`: buyer `196646235922 + 208971104256z`. -/
def route11r166699 : Chain :=
  ⟨⟨196646235922, 208971104256⟩, 17,
    [⟨⟨109124690635, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨9093724219, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨38843701012, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨9093724210, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨184147915483, 195689447424⟩, true, 28, 28⟩], 17⟩

theorem row11r166699_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196646235922 208971104256 :=
  path (face J) hinv route11r166699 (by decide +kernel)

/-- Row (2,11), `t = 166713 + 177147z`: buyer `196662750994 + 208971104256z`. -/
def route11r166713 : Chain :=
  ⟨⟨196662750994, 208971104256⟩, 17,
    [⟨⟨103591901755, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨145511807131, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r166713_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196662750994 208971104256 :=
  path (face J) hinv route11r166713 (by decide +kernel)

/-- Row (2,11), `t = 166758 + 177147z`: buyer `196715835154 + 208971104256z`. -/
def route11r166758 : Chain :=
  ⟨⟨196715835154, 208971104256⟩, 17,
    [⟨⟨9096942772, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨1918886356, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨77714897842, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨51809931892, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r166758_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196715835154 208971104256 :=
  path (face J) hinv route11r166758 (by decide +kernel)

/-- Row (2,11), `t = 166801 + 177147z`: buyer `196766560018 + 208971104256z`. -/
def route11r166801 : Chain :=
  ⟨⟨196766560018, 208971104256⟩, 17,
    [⟨⟨38867468635, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨138195444043, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨5118349780, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨72794307988, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r166801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196766560018 208971104256 :=
  path (face J) hinv route11r166801 (by decide +kernel)

/-- Row (2,11), `t = 166983 + 177147z`: buyer `196981255954 + 208971104256z`. -/
def route11r166983 : Chain :=
  ⟨⟨196981255954, 208971104256⟩, 17,
    [⟨⟨15371803540, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨23057705332, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨72873735346, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨40991476114, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨155639510875, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r166983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 196981255954 208971104256 :=
  path (face J) hinv route11r166983 (by decide +kernel)

/-- Row (2,11), `t = 167064 + 177147z`: buyer `197076807442 + 208971104256z`. -/
def route11r167064 : Chain :=
  ⟨⟨197076807442, 208971104256⟩, 17,
    [⟨⟨166283556274, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨36454542418, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨164045440882, 173946175488⟩, false, 31, 31⟩,
     ⟨⟨155715008347, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r167064_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197076807442 208971104256 :=
  path (face J) hinv route11r167064 (by decide +kernel)

/-- Row (2,11), `t = 167147 + 177147z`: buyer `197174718226 + 208971104256z`. -/
def route11r167147 : Chain :=
  ⟨⟨197174718226, 208971104256⟩, 17,
    [⟨⟨16431226516, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨145890614386, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨43816604050, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r167147_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197174718226 208971104256 :=
  path (face J) hinv route11r167147 (by decide +kernel)

/-- Row (2,11), `t = 167384 + 177147z`: buyer `197454294802 + 208971104256z`. -/
def route11r167384 : Chain :=
  ⟨⟨197454294802, 208971104256⟩, 17,
    [⟨⟨16454524564, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨54786553003, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨146097474571, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r167384_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197454294802 208971104256 :=
  path (face J) hinv route11r167384 (by decide +kernel)

/-- Row (2,11), `t = 167443 + 177147z`: buyer `197523894034 + 208971104256z`. -/
def route11r167443 : Chain :=
  ⟨⟨197523894034, 208971104256⟩, 17,
    [⟨⟨166660785586, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨54805864276, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨609641650, 644972544⟩, false, 15, 15⟩,
     ⟨⟨18268621426, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r167443_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197523894034 208971104256 :=
  path (face J) hinv route11r167443 (by decide +kernel)

/-- Row (2,11), `t = 167532 + 177147z`: buyer `197628882706 + 208971104256z`. -/
def route11r167532 : Chain :=
  ⟨⟨197628882706, 208971104256⟩, 17,
    [⟨⟨61689369268, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨18278331643, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨146226653083, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r167532_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197628882706 208971104256 :=
  path (face J) hinv route11r167532 (by decide +kernel)

/-- Row (2,11), `t = 167551 + 177147z`: buyer `197651296018 + 208971104256z`. -/
def route11r167551 : Chain :=
  ⟨⟨197651296018, 208971104256⟩, 17,
    [⟨⟨73121618386, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨571262644, 603979776⟩, true, 26, 26⟩,
     ⟨⟨7712045812, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨123392731060, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r167551_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197651296018 208971104256 :=
  path (face J) hinv route11r167551 (by decide +kernel)

/-- Row (2,11), `t = 167730 + 177147z`: buyer `197862453010 + 208971104256z`. -/
def route11r167730 : Chain :=
  ⟨⟨197862453010, 208971104256⟩, 17,
    [⟨⟨146399472946, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨52111921780, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r167730_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197862453010 208971104256 :=
  path (face J) hinv route11r167730 (by decide +kernel)

/-- Row (2,11), `t = 167828 + 177147z`: buyer `197978058514 + 208971104256z`. -/
def route11r167828 : Chain :=
  ⟨⟨197978058514, 208971104256⟩, 17,
    [⟨⟨146485010107, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨92697545458, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r167828_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 197978058514 208971104256 :=
  path (face J) hinv route11r167828 (by decide +kernel)

/-- Row (2,11), `t = 168124 + 177147z`: buyer `198327234322 + 208971104256z`. -/
def route11r168124 : Chain :=
  ⟨⟨198327234322, 208971104256⟩, 17,
    [⟨⟨146743367131, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨165086288020, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r168124_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198327234322 208971104256 :=
  path (face J) hinv route11r168124 (by decide +kernel)

/-- Row (2,11), `t = 168249 + 177147z`: buyer `198474690322 + 208971104256z`. -/
def route11r168249 : Chain :=
  ⟨⟨198474690322, 208971104256⟩, 17,
    [⟨⟨73426235284, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨5808129940, 6115295232⟩, false, 23, 23⟩,
     ⟨⟨165209029426, 173946175488⟩, false, 31, 31⟩], 17⟩

theorem row11r168249_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198474690322 208971104256 :=
  path (face J) hinv route11r168249 (by decide +kernel)

/-- Row (2,11), `t = 168453 + 177147z`: buyer `198715338514 + 208971104256z`. -/
def route11r168453 : Chain :=
  ⟨⟨198715338514, 208971104256⟩, 17,
    [⟨⟨104673100123, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨147030527467, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r168453_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198715338514 208971104256 :=
  path (face J) hinv route11r168453 (by decide +kernel)

/-- Row (2,11), `t = 168508 + 177147z`: buyer `198780219154 + 208971104256z`. -/
def route11r168508 : Chain :=
  ⟨⟨198780219154, 208971104256⟩, 17,
    [⟨⟨18384816619, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨73539266491, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨104707275931, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r168508_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198780219154 208971104256 :=
  path (face J) hinv route11r168508 (by decide +kernel)

/-- Row (2,11), `t = 168588 + 177147z`: buyer `198874590994 + 208971104256z`. -/
def route11r168588 : Chain :=
  ⟨⟨198874590994, 208971104256⟩, 17,
    [⟨⟨62078214034, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨62078214043, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨186234642379, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨147148359220, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r168588_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 198874590994 208971104256 :=
  path (face J) hinv route11r168588 (by decide +kernel)

/-- Row (2,11), `t = 168703 + 177147z`: buyer `199010250514 + 208971104256z`. -/
def route11r168703 : Chain :=
  ⟨⟨199010250514, 208971104256⟩, 17,
    [⟨⟨167914898866, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨110436550804, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨147248734411, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r168703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199010250514 208971104256 :=
  path (face J) hinv route11r168703 (by decide +kernel)

/-- Row (2,11), `t = 168738 + 177147z`: buyer `199051538194 + 208971104256z`. -/
def route11r168738 : Chain :=
  ⟨⟨199051538194, 208971104256⟩, 17,
    [⟨⟨82844596882, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨10355574610, 10871635968⟩, true, 27, 27⟩,
     ⟨⟨73639641691, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r168738_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199051538194 208971104256 :=
  path (face J) hinv route11r168738 (by decide +kernel)

/-- Row (2,11), `t = 168925 + 177147z`: buyer `199272132370 + 208971104256z`. -/
def route11r168925 : Chain :=
  ⟨⟨199272132370, 208971104256⟩, 17,
    [⟨⟨78724793035, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨69977593810, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨73721251090, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r168925_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199272132370 208971104256 :=
  path (face J) hinv route11r168925 (by decide +kernel)

/-- Row (2,11), `t = 168983 + 177147z`: buyer `199340551954 + 208971104256z`. -/
def route11r168983 : Chain :=
  ⟨⟨199340551954, 208971104256⟩, 17,
    [⟨⟨16611712660, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨147493126324, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨110619844786, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨44297900434, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r168983_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199340551954 208971104256 :=
  path (face J) hinv route11r168983 (by decide +kernel)

/-- Row (2,11), `t = 168999 + 177147z`: buyer `199359426322 + 208971104256z`. -/
def route11r168999 : Chain :=
  ⟨⟨199359426322, 208971104256⟩, 17,
    [⟨⟨147507091435, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r168999_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199359426322 208971104256 :=
  path (face J) hinv route11r168999 (by decide +kernel)

/-- Row (2,11), `t = 169057 + 177147z`: buyer `199427845906 + 208971104256z`. -/
def route11r169057 : Chain :=
  ⟨⟨199427845906, 208971104256⟩, 17,
    [⟨⟨39393154747, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨73778857723, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r169057_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199427845906 208971104256 :=
  path (face J) hinv route11r169057 (by decide +kernel)

/-- Row (2,11), `t = 169170 + 177147z`: buyer `199561146130 + 208971104256z`. -/
def route11r169170 : Chain :=
  ⟨⟨199561146130, 208971104256⟩, 17,
    [⟨⟨147656344987, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨73828171540, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨55371129364, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨157677942619, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r169170_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199561146130 208971104256 :=
  path (face J) hinv route11r169170 (by decide +kernel)

/-- Row (2,11), `t = 169198 + 177147z`: buyer `199594176274 + 208971104256z`. -/
def route11r169198 : Chain :=
  ⟨⟨199594176274, 208971104256⟩, 17,
    [⟨⟨26284006747, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨124605661618, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨62302830859, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨9230049010, 9663676416⟩, false, 30, 30⟩], 17⟩

theorem row11r169198_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199594176274 208971104256 :=
  path (face J) hinv route11r169198 (by decide +kernel)

/-- Row (2,11), `t = 169341 + 177147z`: buyer `199762865938 + 208971104256z`. -/
def route11r169341 : Chain :=
  ⟨⟨199762865938, 208971104256⟩, 17,
    [⟨⟨73902799252, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨15588871732, 16307453952⟩, false, 26, 26⟩,
     ⟨⟨93533230324, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r169341_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199762865938 208971104256 :=
  path (face J) hinv route11r169341 (by decide +kernel)

/-- Row (2,11), `t = 169354 + 177147z`: buyer `199778201362 + 208971104256z`. -/
def route11r169354 : Chain :=
  ⟨⟨199778201362, 208971104256⟩, 17,
    [⟨⟨168562857394, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨26308240507, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨195095899, 204073344⟩, false, 7, 7⟩,
     ⟨⟨36954236116, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨18477118162, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r169354_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199778201362 208971104256 :=
  path (face J) hinv route11r169354 (by decide +kernel)

/-- Row (2,11), `t = 169415 + 177147z`: buyer `199850159890 + 208971104256z`. -/
def route11r169415 : Chain :=
  ⟨⟨199850159890, 208971104256⟩, 17,
    [⟨⟨16654179988, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨73935093970, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨166353961483, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨49962540043, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨44411146642, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r169415_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199850159890 208971104256 :=
  path (face J) hinv route11r169415 (by decide +kernel)

/-- Row (2,11), `t = 169471 + 177147z`: buyer `199916220178 + 208971104256z`. -/
def route11r169471 : Chain :=
  ⟨⟨199916220178, 208971104256⟩, 17,
    [⟨⟨118468871218, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨83204474068, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨29617217812, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨73959533074, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r169471_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199916220178 208971104256 :=
  path (face J) hinv route11r169471 (by decide +kernel)

/-- Row (2,11), `t = 169485 + 177147z`: buyer `199932735250 + 208971104256z`. -/
def route11r169485 : Chain :=
  ⟨⟨199932735250, 208971104256⟩, 17,
    [⟨⟨187225533460, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨2925398962, 3057647616⟩, true, 22, 22⟩,
     ⟨⟨73965642868, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r169485_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199932735250 208971104256 :=
  path (face J) hinv route11r169485 (by decide +kernel)

/-- Row (2,11), `t = 169522 + 177147z`: buyer `199976382226 + 208971104256z`. -/
def route11r169522 : Chain :=
  ⟨⟨199976382226, 208971104256⟩, 17,
    [⟨⟨158006030356, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨83229513940, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨147963580363, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r169522_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 199976382226 208971104256 :=
  path (face J) hinv route11r169522 (by decide +kernel)

/-- Row (2,11), `t = 169545 + 177147z`: buyer `200003514130 + 208971104256z`. -/
def route11r169545 : Chain :=
  ⟨⟨200003514130, 208971104256⟩, 17,
    [⟨⟨147983655403, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r169545_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200003514130 208971104256 :=
  path (face J) hinv route11r169545 (by decide +kernel)

/-- Row (2,11), `t = 169575 + 177147z`: buyer `200038903570 + 208971104256z`. -/
def route11r169575 : Chain :=
  ⟨⟨200038903570, 208971104256⟩, 17,
    [⟨⟨105370286635, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3704424139, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨44453089675, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨148009840219, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨158055429979, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r169575_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200038903570 208971104256 :=
  path (face J) hinv route11r169575 (by decide +kernel)

/-- Row (2,11), `t = 169752 + 177147z`: buyer `200247701266 + 208971104256z`. -/
def route11r169752 : Chain :=
  ⟨⟨200247701266, 208971104256⟩, 17,
    [⟨⟨74082165364, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨74082165067, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨125013653938, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨93760240555, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r169752_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200247701266 208971104256 :=
  path (face J) hinv route11r169752 (by decide +kernel)

/-- Row (2,11), `t = 169876 + 177147z`: buyer `200393977618 + 208971104256z`. -/
def route11r169876 : Chain :=
  ⟨⟨200393977618, 208971104256⟩, 17,
    [⟨⟨118751986738, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨83403315595, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨52778660914, 55037657088⟩, false, 23, 23⟩,
     ⟨⟨74136280699, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r169876_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200393977618 208971104256 :=
  path (face J) hinv route11r169876 (by decide +kernel)

/-- Row (2,11), `t = 170015 + 177147z`: buyer `200557948690 + 208971104256z`. -/
def route11r170015 : Chain :=
  ⟨⟨200557948690, 208971104256⟩, 17,
    [⟨⟨16713162388, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨37098471115, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨93905505010, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r170015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200557948690 208971104256 :=
  path (face J) hinv route11r170015 (by decide +kernel)

/-- Row (2,11), `t = 170149 + 177147z`: buyer `200716021522 + 208971104256z`. -/
def route11r170149 : Chain :=
  ⟨⟨200716021522, 208971104256⟩, 17,
    [⟨⟨74255421691, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r170149_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200716021522 208971104256 :=
  path (face J) hinv route11r170149 (by decide +kernel)

/-- Row (2,11), `t = 170242 + 177147z`: buyer `200825728786 + 208971104256z`. -/
def route11r170242 : Chain :=
  ⟨⟨200825728786, 208971104256⟩, 17,
    [⟨⟨167166018379, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨37148004091, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r170242_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200825728786 208971104256 :=
  path (face J) hinv route11r170242 (by decide +kernel)

/-- Row (2,11), `t = 170304 + 177147z`: buyer `200898866962 + 208971104256z`. -/
def route11r170304 : Chain :=
  ⟨⟨200898866962, 208971104256⟩, 17,
    [⟨⟨105823271467, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨3720349387, 3869835264⟩, false, 16, 16⟩,
     ⟨⟨44644192651, 46438023168⟩, true, 18, 18⟩,
     ⟨⟨74323065835, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨158734907227, 165112971264⟩, true, 23, 23⟩], 17⟩

theorem row11r170304_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200898866962 208971104256 :=
  path (face J) hinv route11r170304 (by decide +kernel)

/-- Row (2,11), `t = 170368 + 177147z`: buyer `200974364434 + 208971104256z`. -/
def route11r170368 : Chain :=
  ⟨⟨200974364434, 208971104256⟩, 17,
    [⟨⟨169572119986, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨37175498164, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨141150719764, 146767085568⟩, false, 26, 26⟩,
     ⟨⟨55763247250, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨31366826578, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r170368_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 200974364434 208971104256 :=
  path (face J) hinv route11r170368 (by decide +kernel)

/-- Row (2,11), `t = 170430 + 177147z`: buyer `201047502610 + 208971104256z`. -/
def route11r170430 : Chain :=
  ⟨⟨201047502610, 208971104256⟩, 17,
    [⟨⟨169633830322, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨47067362290, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨232693867, 241864704⟩, false, 12, 12⟩,
     ⟨⟨13945885012, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨148756107988, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r170430_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201047502610 208971104256 :=
  path (face J) hinv route11r170430 (by decide +kernel)

/-- Row (2,11), `t = 170446 + 177147z`: buyer `201066376978 + 208971104256z`. -/
def route11r170446 : Chain :=
  ⟨⟨201066376978, 208971104256⟩, 17,
    [⟨⟨39716815195, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨125524749259, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨20920791547, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨55788777460, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨18596259154, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r170446_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201066376978 208971104256 :=
  path (face J) hinv route11r170446 (by decide +kernel)

/-- Row (2,11), `t = 170479 + 177147z`: buyer `201105305362 + 208971104256z`. -/
def route11r170479 : Chain :=
  ⟨⟨201105305362, 208971104256⟩, 17,
    [⟨⟨74399438251, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨41849684020, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨37199719090, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨62774526043, 65229815808⟩, true, 28, 28⟩], 17⟩

theorem row11r170479_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201105305362 208971104256 :=
  path (face J) hinv route11r170479 (by decide +kernel)

/-- Row (2,11), `t = 170489 + 177147z`: buyer `201117101842 + 208971104256z`. -/
def route11r170489 : Chain :=
  ⟨⟨201117101842, 208971104256⟩, 17,
    [⟨⟨148807604827, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r170489_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201117101842 208971104256 :=
  path (face J) hinv route11r170489 (by decide +kernel)

/-- Row (2,11), `t = 170515 + 177147z`: buyer `201147772690 + 208971104256z`. -/
def route11r170515 : Chain :=
  ⟨⟨201147772690, 208971104256⟩, 17,
    [⟨⟨39732893371, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨11772709147, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨37207574587, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r170515_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201147772690 208971104256 :=
  path (face J) hinv route11r170515 (by decide +kernel)

/-- Row (2,11), `t = 170521 + 177147z`: buyer `201154850578 + 208971104256z`. -/
def route11r170521 : Chain :=
  ⟨⟨201154850578, 208971104256⟩, 17,
    [⟨⟨158937165883, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨37208883826, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13244763826, 13759414272⟩, true, 21, 21⟩,
     ⟨⟨37208883700, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨167439977227, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r170521_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201154850578 208971104256 :=
  path (face J) hinv route11r170521 (by decide +kernel)

/-- Row (2,11), `t = 170609 + 177147z`: buyer `201258659602 + 208971104256z`. -/
def route11r170609 : Chain :=
  ⟨⟨201258659602, 208971104256⟩, 17,
    [⟨⟨16771554964, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨74456172082, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨125644790386, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r170609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201258659602 208971104256 :=
  path (face J) hinv route11r170609 (by decide +kernel)

/-- Row (2,11), `t = 170684 + 177147z`: buyer `201347133202 + 208971104256z`. -/
def route11r170684 : Chain :=
  ⟨⟨201347133202, 208971104256⟩, 17,
    [⟨⟨16778927764, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨148977806347, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨125700024178, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨50336783371, 52242776064⟩, true, 15, 15⟩,
     ⟨⟨44743807378, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r170684_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201347133202 208971104256 :=
  path (face J) hinv route11r170684 (by decide +kernel)

/-- Row (2,11), `t = 170695 + 177147z`: buyer `201360109330 + 208971104256z`. -/
def route11r170695 : Chain :=
  ⟨⟨201360109330, 208971104256⟩, 17,
    [⟨⟨18623425915, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨13258278802, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨59662254610, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨106066230427, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r170695_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201360109330 208971104256 :=
  path (face J) hinv route11r170695 (by decide +kernel)

/-- Row (2,11), `t = 170703 + 177147z`: buyer `201369546514 + 208971104256z`. -/
def route11r170703 : Chain :=
  ⟨⟨201369546514, 208971104256⟩, 17,
    [⟨⟨59665050802, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨74497194964, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨148994389972, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r170703_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201369546514 208971104256 :=
  path (face J) hinv route11r170703 (by decide +kernel)

/-- Row (2,11), `t = 170762 + 177147z`: buyer `201439145746 + 208971104256z`. -/
def route11r170762 : Chain :=
  ⟨⟨201439145746, 208971104256⟩, 17,
    [⟨⟨149045886811, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r170762_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201439145746 208971104256 :=
  path (face J) hinv route11r170762 (by decide +kernel)

/-- Row (2,11), `t = 170790 + 177147z`: buyer `201472175890 + 208971104256z`. -/
def route11r170790 : Chain :=
  ⟨⟨201472175890, 208971104256⟩, 17,
    [⟨⟨106125261355, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨74535162994, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r170790_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201472175890 208971104256 :=
  path (face J) hinv route11r170790 (by decide +kernel)

/-- Row (2,11), `t = 170899 + 177147z`: buyer `201600757522 + 208971104256z`. -/
def route11r170899 : Chain :=
  ⟨⟨201600757522, 208971104256⟩, 17,
    [⟨⟨141590655451, 146767085568⟩, true, 26, 26⟩,
     ⟨⟨125858360395, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨55937049076, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨74582732107, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r170899_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201600757522 208971104256 :=
  path (face J) hinv route11r170899 (by decide +kernel)

/-- Row (2,11), `t = 170968 + 177147z`: buyer `201682153234 + 208971104256z`. -/
def route11r170968 : Chain :=
  ⟨⟨201682153234, 208971104256⟩, 17,
    [⟨⟨26558966674, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨74612844667, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r170968_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201682153234 208971104256 :=
  path (face J) hinv route11r170968 (by decide +kernel)

/-- Row (2,11), `t = 171196 + 177147z`: buyer `201951112978 + 208971104256z`. -/
def route11r171196 : Chain :=
  ⟨⟨201951112978, 208971104256⟩, 17,
    [⟨⟨15759635698, 16307453952⟩, true, 26, 26⟩,
     ⟨⟨56034260299, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨56034260308, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨492488596, 509607936⟩, false, 21, 21⟩,
     ⟨⟨149424694066, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r171196_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 201951112978 208971104256 :=
  path (face J) hinv route11r171196 (by decide +kernel)

/-- Row (2,11), `t = 171334 + 177147z`: buyer `202113904402 + 208971104256z`. -/
def route11r171334 : Chain :=
  ⟨⟨202113904402, 208971104256⟩, 17,
    [⟨⟨119771202610, 123834728448⟩, true, 21, 21⟩,
     ⟨⟨56079428779, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨29942800660, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨37386286075, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r171334_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202113904402 208971104256 :=
  path (face J) hinv route11r171334 (by decide +kernel)

/-- Row (2,11), `t = 171410 + 177147z`: buyer `202203557650 + 208971104256z`. -/
def route11r171410 : Chain :=
  ⟨⟨202203557650, 208971104256⟩, 17,
    [⟨⟨16850296468, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨28052152372, 28991029248⟩, true, 30, 30⟩,
     ⟨⟨18701434900, 19327352832⟩, false, 31, 31⟩,
     ⟨⟨149611479211, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨71007010642, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r171410_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202203557650 208971104256 :=
  path (face J) hinv route11r171410 (by decide +kernel)

/-- Row (2,11), `t = 171466 + 177147z`: buyer `202269617938 + 208971104256z`. -/
def route11r171466 : Chain :=
  ⟨⟨202269617938, 208971104256⟩, 17,
    [⟨⟨126275926699, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨149660357563, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r171466_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202269617938 208971104256 :=
  path (face J) hinv route11r171466 (by decide +kernel)

/-- Row (2,11), `t = 171491 + 177147z`: buyer `202299109138 + 208971104256z`. -/
def route11r171491 : Chain :=
  ⟨⟨202299109138, 208971104256⟩, 17,
    [⟨⟨63147168955, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨74841089131, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r171491_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202299109138 208971104256 :=
  path (face J) hinv route11r171491 (by decide +kernel)

/-- Row (2,11), `t = 171528 + 177147z`: buyer `202342756114 + 208971104256z`. -/
def route11r171528 : Chain :=
  ⟨⟨202342756114, 208971104256⟩, 17,
    [⟨⟨74857236427, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨94741189876, 97844723712⟩, false, 27, 27⟩], 17⟩

theorem row11r171528_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202342756114 208971104256 :=
  path (face J) hinv route11r171528 (by decide +kernel)

/-- Row (2,11), `t = 171609 + 177147z`: buyer `202438307602 + 208971104256z`. -/
def route11r171609 : Chain :=
  ⟨⟨202438307602, 208971104256⟩, 17,
    [⟨⟨112338878923, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨74892585970, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r171609_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202438307602 208971104256 :=
  path (face J) hinv route11r171609 (by decide +kernel)

/-- Row (2,11), `t = 171880 + 177147z`: buyer `202757992210 + 208971104256z`. -/
def route11r171880 : Chain :=
  ⟨⟨202757992210, 208971104256⟩, 17,
    [⟨⟨171077055922, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨26700640948, 27518828544⟩, true, 22, 22⟩,
     ⟨⟨37505427067, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r171880_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202757992210 208971104256 :=
  path (face J) hinv route11r171880 (by decide +kernel)

/-- Row (2,11), `t = 171937 + 177147z`: buyer `202825232146 + 208971104256z`. -/
def route11r171937 : Chain :=
  ⟨⟨202825232146, 208971104256⟩, 17,
    [⟨⟨150071459419, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨112553594587, 115964116992⟩, true, 32, 32⟩], 17⟩

theorem row11r171937_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202825232146 208971104256 :=
  path (face J) hinv route11r171937 (by decide +kernel)

/-- Row (2,11), `t = 171991 + 177147z`: buyer `202888933138 + 208971104256z`. -/
def route11r171991 : Chain :=
  ⟨⟨202888933138, 208971104256⟩, 17,
    [⟨⟨126662562091, 130459631616⟩, false, 29, 29⟩,
     ⟨⟨56294472043, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨6679471051, 6879707136⟩, true, 20, 20⟩,
     ⟨⟨75059296075, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r171991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202888933138 208971104256 :=
  path (face J) hinv route11r171991 (by decide +kernel)

/-- Row (2,11), `t = 172015 + 177147z`: buyer `202917244690 + 208971104256z`. -/
def route11r172015 : Chain :=
  ⟨⟨202917244690, 208971104256⟩, 17,
    [⟨⟨80164837387, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨7917514804, 8153726976⟩, true, 25, 25⟩,
     ⟨⟨37534885003, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨150139540018, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r172015_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202917244690 208971104256 :=
  path (face J) hinv route11r172015 (by decide +kernel)

/-- Row (2,11), `t = 172016 + 177147z`: buyer `202918424338 + 208971104256z`. -/
def route11r172016 : Chain :=
  ⟨⟨202918424338, 208971104256⟩, 17,
    [⟨⟨16909868692, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨150140412820, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨84453982228, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨45092983186, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r172016_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 202918424338 208971104256 :=
  path (face J) hinv route11r172016 (by decide +kernel)

/-- Row (2,11), `t = 172104 + 177147z`: buyer `203022233362 + 208971104256z`. -/
def route11r172104 : Chain :=
  ⟨⟨203022233362, 208971104256⟩, 17,
    [⟨⟨171300009394, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨150217221682, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨80206314418, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨53470876276, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r172104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203022233362 208971104256 :=
  path (face J) hinv route11r172104 (by decide +kernel)

/-- Row (2,11), `t = 172190 + 177147z`: buyer `203123683090 + 208971104256z`. -/
def route11r172190 : Chain :=
  ⟨⟨203123683090, 208971104256⟩, 17,
    [⟨⟨180554384971, 185752092672⟩, true, 20, 20⟩,
     ⟨⟨84539410354, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨37573071220, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r172190_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203123683090 208971104256 :=
  path (face J) hinv route11r172190 (by decide +kernel)

/-- Row (2,11), `t = 172215 + 177147z`: buyer `203153174290 + 208971104256z`. -/
def route11r172215 : Chain :=
  ⟨⟨203153174290, 208971104256⟩, 17,
    [⟨⟨60193533106, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨9522805042, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨3344085172, 3439853568⟩, true, 19, 19⟩,
     ⟨⟨4458780235, 4586471424⟩, false, 21, 21⟩,
     ⟨⟨75157052788, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r172215_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203153174290 208971104256 :=
  path (face J) hinv route11r172215 (by decide +kernel)

/-- Row (2,11), `t = 172285 + 177147z`: buyer `203235749650 + 208971104256z`. -/
def route11r172285 : Chain :=
  ⟨⟨203235749650, 208971104256⟩, 17,
    [⟨⟨150375203515, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨150375202516, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨150375203506, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨142738962715, 146767085568⟩, true, 26, 26⟩], 17⟩

theorem row11r172285_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203235749650 208971104256 :=
  path (face J) hinv route11r172285 (by decide +kernel)

/-- Row (2,11), `t = 172288 + 177147z`: buyer `203239288594 + 208971104256z`. -/
def route11r172288 : Chain :=
  ⟨⟨203239288594, 208971104256⟩, 17,
    [⟨⟨126881287282, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨42293762443, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨150377822002, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r172288_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203239288594 208971104256 :=
  path (face J) hinv route11r172288 (by decide +kernel)

/-- Row (2,11), `t = 172396 + 177147z`: buyer `203366690578 + 208971104256z`. -/
def route11r172396 : Chain :=
  ⟨⟨203366690578, 208971104256⟩, 17,
    [⟨⟨9404505460, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨150472087435, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨13390399378, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨60256797202, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨107123195035, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r172396_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203366690578 208971104256 :=
  path (face J) hinv route11r172396 (by decide +kernel)

/-- Row (2,11), `t = 172463 + 177147z`: buyer `203445726994 + 208971104256z`. -/
def route11r172463 : Chain :=
  ⟨⟨203445726994, 208971104256⟩, 17,
    [⟨⟨16953810580, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨75265283476, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨37632641716, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r172463_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203445726994 208971104256 :=
  path (face J) hinv route11r172463 (by decide +kernel)

/-- Row (2,11), `t = 172537 + 177147z`: buyer `203533020946 + 208971104256z`. -/
def route11r172537 : Chain :=
  ⟨⟨203533020946, 208971104256⟩, 17,
    [⟨⟨107210809387, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨9412197202, 9663676416⟩, false, 30, 30⟩,
     ⟨⟨2385152596, 2448880128⟩, false, 9, 9⟩,
     ⟨⟨8934234139, 9172942848⟩, false, 22, 22⟩,
     ⟨⟨75297578059, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r172537_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203533020946 208971104256 :=
  path (face J) hinv route11r172537 (by decide +kernel)

/-- Row (2,11), `t = 172864 + 177147z`: buyer `203918765842 + 208971104256z`. -/
def route11r172864 : Chain :=
  ⟨⟨203918765842, 208971104256⟩, 17,
    [⟨⟨40280250034, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨47739555604, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨150880570804, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r172864_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 203918765842 208971104256 :=
  path (face J) hinv route11r172864 (by decide +kernel)

/-- Row (2,11), `t = 173098 + 177147z`: buyer `204194803474 + 208971104256z`. -/
def route11r173098 : Chain :=
  ⟨⟨204194803474, 208971104256⟩, 17,
    [⟨⟨37771203115, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨1991840788, 2038431744⟩, false, 23, 23⟩,
     ⟨⟨63738905275, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r173098_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204194803474 208971104256 :=
  path (face J) hinv route11r173098 (by decide +kernel)

/-- Row (2,11), `t = 173104 + 177147z`: buyer `204201881362 + 208971104256z`. -/
def route11r173104 : Chain :=
  ⟨⟨204201881362, 208971104256⟩, 17,
    [⟨⟨84988152811, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨84988152820, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨151090049467, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r173104_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204201881362 208971104256 :=
  path (face J) hinv route11r173104 (by decide +kernel)

/-- Row (2,11), `t = 173137 + 177147z`: buyer `204240809746 + 208971104256z`. -/
def route11r173137 : Chain :=
  ⟨⟨204240809746, 208971104256⟩, 17,
    [⟨⟨172328183218, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨60515795476, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨151118852788, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r173137_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204240809746 208971104256 :=
  path (face J) hinv route11r173137 (by decide +kernel)

/-- Row (2,11), `t = 173158 + 177147z`: buyer `204265582354 + 208971104256z`. -/
def route11r173158 : Chain :=
  ⟨⟨204265582354, 208971104256⟩, 17,
    [⟨⟨85014664948, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨18892147771, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r173158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204265582354 208971104256 :=
  path (face J) hinv route11r173158 (by decide +kernel)

/-- Row (2,11), `t = 173163 + 177147z`: buyer `204271480594 + 208971104256z`. -/
def route11r173163 : Chain :=
  ⟨⟨204271480594, 208971104256⟩, 17,
    [⟨⟨75570773140, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨113356159732, 115964116992⟩, false, 32, 32⟩], 17⟩

theorem row11r173163_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204271480594 208971104256 :=
  path (face J) hinv route11r173163 (by decide +kernel)

/-- Row (2,11), `t = 173261 + 177147z`: buyer `204387086098 + 208971104256z`. -/
def route11r173261 : Chain :=
  ⟨⟨204387086098, 208971104256⟩, 17,
    [⟨⟨56710156276, 57982058496⟩, true, 31, 31⟩,
     ⟨⟨14177539090, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨332286130, 339738624⟩, true, 22, 22⟩,
     ⟨⟨113420340658, 115964116992⟩, false, 32, 32⟩,
     ⟨⟨1460242, 1492992⟩, true, 11, 11⟩,
     ⟨⟨75613541716, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r173261_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204387086098 208971104256 :=
  path (face J) hinv route11r173261 (by decide +kernel)

/-- Row (2,11), `t = 173400 + 177147z`: buyer `204551057170 + 208971104256z`. -/
def route11r173400 : Chain :=
  ⟨⟨204551057170, 208971104256⟩, 17,
    [⟨⟨97081849396, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨63850108987, 65229815808⟩, true, 28, 28⟩,
     ⟨⟨80810294194, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨151348406491, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r173400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204551057170 208971104256 :=
  path (face J) hinv route11r173400 (by decide +kernel)

/-- Row (2,11), `t = 173653 + 177147z`: buyer `204849508114 + 208971104256z`. -/
def route11r173653 : Chain :=
  ⟨⟨204849508114, 208971104256⟩, 17,
    [⟨⟨17984044603, 18345885696⟩, true, 23, 23⟩,
     ⟨⟨23978726155, 24461180928⟩, false, 25, 25⟩,
     ⟨⟨148016827, 150994944⟩, true, 24, 24⟩,
     ⟨⟨37892307979, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r173653_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 204849508114 208971104256 :=
  path (face J) hinv route11r173653 (by decide +kernel)

/-- Row (2,11), `t = 173805 + 177147z`: buyer `205028814610 + 208971104256z`. -/
def route11r173805 : Chain :=
  ⟨⟨205028814610, 208971104256⟩, 17,
    [⟨⟨18962737714, 19327352832⟩, true, 31, 31⟩,
     ⟨⟨53999358580, 55037657088⟩, false, 23, 23⟩], 17⟩

theorem row11r173805_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205028814610 208971104256 :=
  path (face J) hinv route11r173805 (by decide +kernel)

/-- Row (2,11), `t = 173910 + 177147z`: buyer `205152677650 + 208971104256z`. -/
def route11r173910 : Chain :=
  ⟨⟨205152677650, 208971104256⟩, 17,
    [⟨⟨108063961867, 110075314176⟩, false, 24, 24⟩,
     ⟨⟨42691935538, 43486543872⟩, false, 29, 29⟩,
     ⟨⟨9487096786, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨48028427506, 48922361856⟩, false, 26, 26⟩], 17⟩

theorem row11r173910_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205152677650 208971104256 :=
  path (face J) hinv route11r173910 (by decide +kernel)

/-- Row (2,11), `t = 173923 + 177147z`: buyer `205168013074 + 208971104256z`. -/
def route11r173923 : Chain :=
  ⟨⟨205168013074, 208971104256⟩, 17,
    [⟨⟨72048026539, 73383542784⟩, true, 25, 25⟩,
     ⟨⟨151804895419, 154618822656⟩, true, 34, 34⟩], 17⟩

theorem row11r173923_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205168013074 208971104256 :=
  path (face J) hinv route11r173923 (by decide +kernel)

/-- Row (2,11), `t = 173977 + 177147z`: buyer `205231714066 + 208971104256z`. -/
def route11r173977 : Chain :=
  ⟨⟨205231714066, 208971104256⟩, 17,
    [⟨⟨54052797106, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨192187723186, 195689447424⟩, false, 28, 28⟩,
     ⟨⟨75926014066, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨18981503515, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r173977_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205231714066 208971104256 :=
  path (face J) hinv route11r173977 (by decide +kernel)

/-- Row (2,11), `t = 174097 + 177147z`: buyer `205373271826 + 208971104256z`. -/
def route11r174097 : Chain :=
  ⟨⟨205373271826, 208971104256⟩, 17,
    [⟨⟨75978383707, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨48080070964, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨13522519954, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨60851339794, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨108180159643, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r174097_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205373271826 208971104256 :=
  path (face J) hinv route11r174097 (by decide +kernel)

/-- Row (2,11), `t = 174229 + 177147z`: buyer `205528985362 + 208971104256z`. -/
def route11r174229 : Chain :=
  ⟨⟨205528985362, 208971104256⟩, 17,
    [⟨⟨21385122283, 21743271936⟩, true, 28, 28⟩,
     ⟨⟨85540489138, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨422899147, 429981696⟩, false, 16, 16⟩,
     ⟨⟨152071980724, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r174229_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205528985362 208971104256 :=
  path (face J) hinv route11r174229 (by decide +kernel)

/-- Row (2,11), `t = 174373 + 177147z`: buyer `205698854674 + 208971104256z`. -/
def route11r174373 : Chain :=
  ⟨⟨205698854674, 208971104256⟩, 17,
    [⟨⟨76098833947, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨7134265684, 7247757312⟩, true, 28, 28⟩,
     ⟨⟨4756177108, 4831838208⟩, false, 29, 29⟩,
     ⟨⟨171222376411, 173946175488⟩, true, 31, 31⟩], 17⟩

theorem row11r174373_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205698854674 208971104256 :=
  path (face J) hinv route11r174373 (by decide +kernel)

/-- Row (2,11), `t = 174400 + 177147z`: buyer `205730705170 + 208971104256z`. -/
def route11r174400 : Chain :=
  ⟨⟨205730705170, 208971104256⟩, 17,
    [⟨⟨97641721396, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨152221234267, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨128436666580, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨64218333259, 65229815808⟩, false, 28, 28⟩,
     ⟨⟨128436666418, 130459631616⟩, false, 29, 29⟩], 17⟩

theorem row11r174400_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 205730705170 208971104256 :=
  path (face J) hinv route11r174400 (by decide +kernel)

/-- Row (2,11), `t = 174722 + 177147z`: buyer `206110551826 + 208971104256z`. -/
def route11r174722 : Chain :=
  ⟨⟨206110551826, 208971104256⟩, 17,
    [⟨⟨40713195412, 41278242816⟩, true, 21, 21⟩,
     ⟨⟨18094753531, 18345885696⟩, false, 23, 23⟩,
     ⟨⟨22901172436, 23219011584⟩, true, 17, 17⟩,
     ⟨⟨114376713931, 115964116992⟩, true, 32, 32⟩,
     ⟨⟨152502284818, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r174722_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206110551826 208971104256 :=
  path (face J) hinv route11r174722 (by decide +kernel)

/-- Row (2,11), `t = 174796 + 177147z`: buyer `206197845778 + 208971104256z`. -/
def route11r174796 : Chain :=
  ⟨⟨206197845778, 208971104256⟩, 17,
    [⟨⟨173979432370, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨171637733323, 173946175488⟩, true, 31, 31⟩,
     ⟨⟨76283437042, 77309411328⟩, false, 33, 33⟩,
     ⟨⟨19070859259, 19327352832⟩, false, 31, 31⟩], 17⟩

theorem row11r174796_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206197845778 208971104256 :=
  path (face J) hinv route11r174796 (by decide +kernel)

/-- Row (2,11), `t = 174801 + 177147z`: buyer `206203744018 + 208971104256z`. -/
def route11r174801 : Chain :=
  ⟨⟨206203744018, 208971104256⟩, 17,
    [⟨⟨76285619092, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨61097405716, 61917364224⟩, false, 20, 20⟩,
     ⟨⟨72411740011, 73383542784⟩, false, 25, 25⟩], 17⟩

theorem row11r174801_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206203744018 208971104256 :=
  path (face J) hinv route11r174801 (by decide +kernel)

/-- Row (2,11), `t = 174847 + 177147z`: buyer `206258007826 + 208971104256z`. -/
def route11r174847 : Chain :=
  ⟨⟨206258007826, 208971104256⟩, 17,
    [⟨⟨76305694132, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨85843905355, 86973087744⟩, true, 30, 30⟩,
     ⟨⟨64382929435, 65229815808⟩, false, 28, 28⟩], 17⟩

theorem row11r174847_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206258007826 208971104256 :=
  path (face J) hinv route11r174847 (by decide +kernel)

/-- Row (2,11), `t = 175245 + 177147z`: buyer `206727507730 + 208971104256z`. -/
def route11r175245 : Chain :=
  ⟨⟨206727507730, 208971104256⟩, 17,
    [⟨⟨38239693426, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨5377456891, 5435817984⟩, false, 26, 26⟩,
     ⟨⟨86039310322, 86973087744⟩, false, 30, 30⟩,
     ⟨⟨152958773746, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r175245_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206727507730 208971104256 :=
  path (face J) hinv route11r175245 (by decide +kernel)

/-- Row (2,11), `t = 175268 + 177147z`: buyer `206754639634 + 208971104256z`. -/
def route11r175268 : Chain :=
  ⟨⟨206754639634, 208971104256⟩, 17,
    [⟨⟨91890950932, 92876046336⟩, true, 19, 19⟩,
     ⟨⟨30630316978, 30958682112⟩, false, 19, 19⟩,
     ⟨⟨30630316987, 30958682112⟩, true, 19, 19⟩,
     ⟨⟨152978848786, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r175268_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206754639634 208971104256 :=
  path (face J) hinv route11r175268 (by decide +kernel)

/-- Row (2,11), `t = 175275 + 177147z`: buyer `206762897170 + 208971104256z`. -/
def route11r175275 : Chain :=
  ⟨⟨206762897170, 208971104256⟩, 17,
    [⟨⟨48405397051, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨57369359467, 57982058496⟩, false, 31, 31⟩,
     ⟨⟨38246239531, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨21513509803, 21743271936⟩, false, 28, 28⟩,
     ⟨⟨152984958580, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r175275_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206762897170 208971104256 :=
  path (face J) hinv route11r175275 (by decide +kernel)

/-- Row (2,11), `t = 175459 + 177147z`: buyer `206979952402 + 208971104256z`. -/
def route11r175459 : Chain :=
  ⟨⟨206979952402, 208971104256⟩, 17,
    [⟨⟨61327393291, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨5110616107, 5159780352⟩, true, 18, 18⟩,
     ⟨⟨153145558891, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r175459_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 206979952402 208971104256 :=
  path (face J) hinv route11r175459 (by decide +kernel)

/-- Row (2,11), `t = 175555 + 177147z`: buyer `207093198610 + 208971104256z`. -/
def route11r175555 : Chain :=
  ⟨⟨207093198610, 208971104256⟩, 17,
    [⟨⟨38307337579, 38654705664⟩, true, 32, 32⟩,
     ⟨⟨13635766162, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨61360947730, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨109086129307, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r175555_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207093198610 208971104256 :=
  path (face J) hinv route11r175555 (by decide +kernel)

/-- Row (2,11), `t = 175798 + 177147z`: buyer `207379853074 + 208971104256z`. -/
def route11r175798 : Chain :=
  ⟨⟨207379853074, 208971104256⟩, 17,
    [⟨⟨14385135700, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨2633995, 2654208⟩, false, 15, 15⟩,
     ⟨⟨38360358676, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨153441447508, 154618822656⟩, false, 34, 34⟩,
     ⟨⟨109237124251, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r175798_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207379853074 208971104256 :=
  path (face J) hinv route11r175798 (by decide +kernel)

/-- Row (2,11), `t = 175857 + 177147z`: buyer `207449452306 + 208971104256z`. -/
def route11r175857 : Chain :=
  ⟨⟨207449452306, 208971104256⟩, 17,
    [⟨⟨175035475378, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨12141531730, 12230590464⟩, true, 24, 24⟩,
     ⟨⟨153492944347, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r175857_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207449452306 208971104256 :=
  path (face J) hinv route11r175857 (by decide +kernel)

/-- Row (2,11), `t = 175945 + 177147z`: buyer `207553261330 + 208971104256z`. -/
def route11r175945 : Chain :=
  ⟨⟨207553261330, 208971104256⟩, 17,
    [⟨⟨175123064242, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨61497262612, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨48590429716, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨5398936651, 5435817984⟩, true, 26, 26⟩,
     ⟨⟨76784876596, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r175945_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207553261330 208971104256 :=
  path (face J) hinv route11r175945 (by decide +kernel)

/-- Row (2,11), `t = 176020 + 177147z`: buyer `207641734930 + 208971104256z`. -/
def route11r176020 : Chain :=
  ⟨⟨207641734930, 208971104256⟩, 17,
    [⟨⟨175197713842, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨76817607634, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r176020_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207641734930 208971104256 :=
  path (face J) hinv route11r176020 (by decide +kernel)

/-- Row (2,11), `t = 176094 + 177147z`: buyer `207729028882 + 208971104256z`. -/
def route11r176094 : Chain :=
  ⟨⟨207729028882, 208971104256⟩, 17,
    [⟨⟨175271368114, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨153699804523, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨153699804532, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r176094_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207729028882 208971104256 :=
  path (face J) hinv route11r176094 (by decide +kernel)

/-- Row (2,11), `t = 176110 + 177147z`: buyer `207747903250 + 208971104256z`. -/
def route11r176110 : Chain :=
  ⟨⟨207747903250, 208971104256⟩, 17,
    [⟨⟨164146491451, 165112971264⟩, true, 23, 23⟩,
     ⟨⟨43231997746, 43486543872⟩, true, 29, 29⟩,
     ⟨⟨38428442443, 38654705664⟩, false, 32, 32⟩], 17⟩

theorem row11r176110_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207747903250 208971104256 :=
  path (face J) hinv route11r176110 (by decide +kernel)

/-- Row (2,11), `t = 176158 + 177147z`: buyer `207804526354 + 208971104256z`. -/
def route11r176158 : Chain :=
  ⟨⟨207804526354, 208971104256⟩, 17,
    [⟨⟨175335069106, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨32432835691, 32614907904⟩, true, 27, 27⟩,
     ⟨⟨129731342770, 130459631616⟩, true, 29, 29⟩,
     ⟨⟨76877832754, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r176158_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207804526354 208971104256 :=
  path (face J) hinv route11r176158 (by decide +kernel)

/-- Row (2,11), `t = 176290 + 177147z`: buyer `207960239890 + 208971104256z`. -/
def route11r176290 : Chain :=
  ⟨⟨207960239890, 208971104256⟩, 17,
    [⟨⟨54771421195, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨48685707739, 48922361856⟩, false, 26, 26⟩,
     ⟨⟨76935439387, 77309411328⟩, true, 33, 33⟩], 17⟩

theorem row11r176290_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 207960239890 208971104256 :=
  path (face J) hinv route11r176290 (by decide +kernel)

/-- Row (2,11), `t = 176380 + 177147z`: buyer `208066408210 + 208971104256z`. -/
def route11r176380 : Chain :=
  ⟨⟨208066408210, 208971104256⟩, 17,
    [⟨⟨194842251442, 195689447424⟩, true, 28, 28⟩,
     ⟨⟨856240363, 859963392⟩, true, 17, 17⟩,
     ⟨⟨153949433275, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r176380_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208066408210 208971104256 :=
  path (face J) hinv route11r176380 (by decide +kernel)

/-- Row (2,11), `t = 176505 + 177147z`: buyer `208213864210 + 208971104256z`. -/
def route11r176505 : Chain :=
  ⟨⟨208213864210, 208971104256⟩, 17,
    [⟨⟨109676438731, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨109676438740, 110075314176⟩, true, 24, 24⟩,
     ⟨⟨77029268338, 77309411328⟩, true, 33, 33⟩,
     ⟨⟨154058536747, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r176505_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208213864210 208971104256 :=
  path (face J) hinv route11r176505 (by decide +kernel)

/-- Row (2,11), `t = 176527 + 177147z`: buyer `208239816466 + 208971104256z`. -/
def route11r176527 : Chain :=
  ⟨⟨208239816466, 208971104256⟩, 17,
    [⟨⟨9629858683, 9663676416⟩, true, 30, 30⟩,
     ⟨⟨13711263634, 13759414272⟩, false, 21, 21⟩,
     ⟨⟨61700686354, 61917364224⟩, true, 20, 20⟩,
     ⟨⟨109690109083, 110075314176⟩, true, 24, 24⟩], 17⟩

theorem row11r176527_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208239816466 208971104256 :=
  path (face J) hinv route11r176527 (by decide +kernel)

/-- Row (2,11), `t = 176586 + 177147z`: buyer `208309415698 + 208971104256z`. -/
def route11r176586 : Chain :=
  ⟨⟨208309415698, 208971104256⟩, 17,
    [⟨⟨98865601588, 99179645184⟩, false, 8, 8⟩,
     ⟨⟨54863385202, 55037657088⟩, true, 23, 23⟩,
     ⟨⟨48767453515, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨77064617899, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r176586_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208309415698 208971104256 :=
  path (face J) hinv route11r176586 (by decide +kernel)

/-- Row (2,11), `t = 176633 + 177147z`: buyer `208364859154 + 208971104256z`. -/
def route11r176633 : Chain :=
  ⟨⟨208364859154, 208971104256⟩, 17,
    [⟨⟨17363738260, 17414258688⟩, true, 15, 15⟩,
     ⟨⟨2408910292, 2415919104⟩, true, 28, 28⟩,
     ⟨⟨8130072340, 8153726976⟩, false, 25, 25⟩,
     ⟨⟨38542564468, 38654705664⟩, false, 32, 32⟩,
     ⟨⟨46303302034, 46438023168⟩, false, 18, 18⟩], 17⟩

theorem row11r176633_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208364859154 208971104256 :=
  path (face J) hinv route11r176633 (by decide +kernel)

/-- Row (2,11), `t = 176890 + 177147z`: buyer `208668028690 + 208971104256z`. -/
def route11r176890 : Chain :=
  ⟨⟨208668028690, 208971104256⟩, 17,
    [⟨⟨14474491444, 14495514624⟩, true, 29, 29⟩,
     ⟨⟨154394575444, 154618822656⟩, false, 34, 34⟩], 17⟩

theorem row11r176890_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208668028690 208971104256 :=
  path (face J) hinv route11r176890 (by decide +kernel)

/-- Row (2,11), `t = 176929 + 177147z`: buyer `208714034962 + 208971104256z`. -/
def route11r176929 : Chain :=
  ⟨⟨208714034962, 208971104256⟩, 17,
    [⟨⟨154428615730, 154618822656⟩, true, 34, 34⟩,
     ⟨⟨32574786130, 32614907904⟩, false, 27, 27⟩], 17⟩

theorem row11r176929_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208714034962 208971104256 :=
  path (face J) hinv route11r176929 (by decide +kernel)

/-- Row (2,11), `t = 176991 + 177147z`: buyer `208787173138 + 208971104256z`. -/
def route11r176991 : Chain :=
  ⟨⟨208787173138, 208971104256⟩, 17,
    [⟨⟨176164177330, 176319369216⟩, false, 12, 12⟩,
     ⟨⟨48879301618, 48922361856⟩, true, 26, 26⟩,
     ⟨⟨169719796, 169869312⟩, true, 21, 21⟩,
     ⟨⟨77241365524, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r176991_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208787173138 208971104256 :=
  path (face J) hinv route11r176991 (by decide +kernel)

/-- Row (2,11), `t = 177037 + 177147z`: buyer `208841436946 + 208971104256z`. -/
def route11r177037 : Chain :=
  ⟨⟨208841436946, 208971104256⟩, 17,
    [⟨⟨82505259019, 82556485632⟩, true, 22, 22⟩,
     ⟨⟨9789442354, 9795520512⟩, false, 11, 11⟩,
     ⟨⟨4074333778, 4076863488⟩, true, 24, 24⟩,
     ⟨⟨1358111188, 1358954496⟩, true, 24, 24⟩,
     ⟨⟨77261440564, 77309411328⟩, false, 33, 33⟩], 17⟩

theorem row11r177037_line (hinv : ∀ n, P n ↔ P (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) P 208841436946 208971104256 :=
  path (face J) hinv route11r177037 (by decide +kernel)

end CollatzConjecture.UnifiedTernary177147Row11B
